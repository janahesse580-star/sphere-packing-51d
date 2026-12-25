module

public import PackingM.Triangles

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form Harmonic

/-- Explicit positive rational numbers. Keeping numerator and denominator
separate makes all integer operations transparent to the kernel. -/
structure PosRat where
  n : ℕ
  d : ℕ
  ok : 0 < n ∧ 0 < d

namespace PosRat
variable (q : PosRat)
def val : ℝ := (q.n:ℝ) / q.d
def form : Form := (Form.num q.n).frac q.d
def inverse : Form := (Form.num q.d).frac q.n
theorem pos : 0 < q.val :=
  div_pos (Nat.cast_pos.mpr q.ok.1) (Nat.cast_pos.mpr q.ok.2)
theorem ev (x : ℝ) : eval x q.form = q.val := by simp [form,eval,val]
theorem inv_ev (x : ℝ) : eval x q.inverse = 1/q.val := by simp [inverse,eval,val]
end PosRat


def OnInterval (a : Form) : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ eval x a
def OnRay (a : Form) : Prop := ∀ x : ℝ, 0 ≤ x → 0 ≤ eval x a

structure Input where
  ang : Shape
  g : Mixed.Value
  a : ℕ
  inc : PosRat
  A₀ : PosRat
  B₀ : PosRat
  S₀ : PosRat
  a_pos : 0 < a
  ac : List ℤ
  bc : List ℤ
  den : ℕ
  weights : List ℤ

namespace Input
variable (D : Input)

def R := 1 + D.inc.val
def A (x : ℝ) := horner x D.ac / D.den
def B (x : ℝ) := horner x D.bc / D.den

def aF (s : Form) : Form := (Form.poly s D.ac).frac D.den
def bF (s : Form) : Form := (Form.poly s D.bc).frac D.den

theorem a_ev (x : ℝ) (s : Form) : eval x (D.aF s) = D.A (eval x s) := by
  rw [aF,eval,eval_poly,A]
theorem b_ev (x : ℝ) (s : Form) : eval x (D.bF s) = D.B (eval x s) := by
  rw [bF,eval,eval_poly,B]

theorem r_gt : 1 < D.R := lt_add_of_pos_right _ D.inc.pos

theorem a_ge : (1:ℝ) ≤ D.a := by
  exact_mod_cast (show 1 ≤ D.a from D.a_pos)


def offset := (Form.num D.a).mul D.inc.form
def spaceGoal :=
  (D.aF (((Form.num D.a).add D.offset).add var)).neg

def freqGoal := D.bF var

theorem offset_ev (x : ℝ) : eval x D.offset = (D.a:ℝ)*D.inc.val := by
  simp only [offset,eval,PosRat.ev,Int.cast_natCast]

theorem freq_pos (h : OnRay D.freqGoal) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ D.B x := by
  have hh := h x hx
  rwa [freqGoal,b_ev,eval] at hh

theorem exterior (hs : OnRay D.spaceGoal) (x : ℝ) (hx : D.a*D.R ≤ x) : D.A x ≤ 0 := by
  have h := hs (x-D.a*D.R) (sub_nonneg.mpr hx)
  simp only [spaceGoal,eval,a_ev,offset_ev,Int.cast_natCast] at h
  rw [show D.a+D.a*D.inc.val + (x-D.a*D.R) = x by unfold R; ring] at h
  exact neg_nonneg.mp h


def Diagonal : Prop := ∀ s : ℝ, 1 ≤ s → s ≤ D.R →
    D.A (D.a*s) ≤ Real.exp (D.a*s) * (-(D.g.val * D.ang.diag s))

theorem radial_diag (hc : D.Diagonal) (he : OnRay D.spaceGoal)
    (hw : ∀ s, D.R < s → D.ang.W s = 0) (s : ℝ) (hs : 1 ≤ s) :
    Real.exp (-(D.a*s)) * D.A (D.a*s) + D.g.val * D.ang.diag s ≤ 0 := by
  rcases le_or_gt s D.R with h | h
  · have h' := mul_le_mul_of_nonneg_left (hc s hs h) (Real.exp_pos (-(D.a*s))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel,Real.exp_zero,one_mul] at h'
    linarith only [h']
  rw [show D.ang.diag s = 0 by simp [Shape.diag,hw s h],mul_zero,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (D.exterior he _ (mul_le_mul_of_nonneg_left h.le (by positivity)))
end Input

end
end PackingM
