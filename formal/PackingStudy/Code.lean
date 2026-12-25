module

public import PackingM.Endpoints

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

open Harmonic Form

/-- Uniform cardinality bound on a set of directions. -/
def CodeBound (d : ℕ) (s : ℝ) (c : ℕ) : Prop :=
  ∀ {I : Type} (w : Finset I) (z : I → Vec d), (∀ i, rad (z i) = 1) →
    (∀ i ∈ w, ∀ j ∈ w, i ≠ j → -1 ≤ ip (z i) (z j) ∧ ip (z i) (z j) ≤ s) →
      w.card ≤ c

theorem CodeBound.lower {d n c : ℕ} {s : ℝ} (h : CodeBound d s c) (hn : n ≤ d) :
    CodeBound n s c := by
  induction hn with
  | refl => exact h
  | step h₀ ih =>
    apply ih
    intro I w z hz hp
    let y := fun i => Fin.cons (α:=fun _ => ℝ) (0:ℝ) (z i)
    have he (i j : I) : ip (y i) (y j) = ip (z i) (z j) := by
      simp [ip,Fin.sum_univ_succ,y]
    apply h w y
    · intro i; rw [rad,he]; exact hz i
    · simpa only [he] using hp

/-- Delsarte's diagonal comparison for a positive constant term and a
Gram remainder. The upper endpoint c+1 must be strict. -/
theorem diagonal_comparison {d c : ℕ} {s v : ℝ} {f : ℝ → ℝ} {K : Vec d → Vec d → ℝ}
    (hk : Gram K) (hv : 0 < v)
    (h : ∀ {x y}, rad x = 1 → rad y = 1 → f (ip x y) = v + K x y)
    (hn : ∀ t, -1 ≤ t → t ≤ s → f t ≤ 0)
    (hr : f 1 < ((c:ℝ)+1) * v) : CodeBound d s c := by
  classical
  intro I w z hz hp
  by_contra! hc
  have hw : w.Nonempty := Finset.card_pos.mp (by omega)
  have hcv : (c:ℝ)+1 ≤ w.card := by exact_mod_cast hc
  have hh : f 1 < (w.card:ℝ)*v := hr.trans_le (mul_le_mul_of_nonneg_right hcv hv.le)
  have total := hk.nonnegative w z
  refine (not_lt_of_ge total) (Finset.sum_neg ?_ hw)
  intro i hi
  have hrow : ∑ j ∈ w, f (ip (z i) (z j)) ≤ f 1 := by
    rw [← Finset.sum_erase_add _ _ hi,show ip (z i) (z i) = 1 from hz i]
    apply add_le_of_nonpos_left
    apply Finset.sum_nonpos
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact hn _ (hp i hi j hj hne.symm).1 (hp i hi j hj hne.symm).2
  simp only [h (hz _) (hz _), Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul] at hrow
  linarith only [hrow,hh]

/-- The tested polynomial is a natural multiple of
(D t - N) (1+t)^b K(t)^2. -/
structure Barrier where
  s : PosRat
  b : ℕ
  k : List ℤ
  gain : ℕ
  base : ℕ
  weights : List ℕ

namespace Barrier

variable (B : Barrier)

def lhs : Form :=
  let g := (Form.num B.gain).mul (((Form.num B.s.d).mul var).add (Form.num B.s.n).neg)
  (g.mul (((Form.num 1).add var).pow B.b)).mul ((poly var B.k).pow 2)

def rhs (d : ℕ) := (Form.num B.base).add (blendForm d 1 B.weights)

def diag : ℤ := (B.gain:ℤ)*(B.s.d-(B.s.n:ℤ))*2^B.b*B.k.sum^2

theorem val_diag : eval 1 B.lhs = B.diag := by
  have he (t : List ℤ) : horner 1 t = (t.sum:ℝ) := by
    induction t with
    | nil => simp [horner]
    | cons z t ih => simp [horner,ih]
  simp only [lhs,eval,eval_poly,Int.cast_one,Int.cast_natCast,he,diag,Int.cast_mul,
    Int.cast_pow,Int.cast_sub,Int.cast_ofNat,← sub_eq_add_neg,mul_one,one_add_one_eq_two]

theorem valid {d c M : ℕ} (h : Verified M B.lhs (B.rhs d) = true)
    (hv : 0 < B.base) (hb : B.diag < ((c:ℤ)+1)*B.base) : CodeBound d B.s.val c := by
  apply diagonal_comparison (s:=B.s.val) (f:=fun t => eval t B.lhs)
    (Gram.blended d 1 B.weights) (Nat.cast_pos.mpr hv)
  · intro x y hx hy
    rw [identity h,rhs,eval,eval,Int.cast_natCast,blendForm_correct hx hy]
  · intro t h1 hs
    have h2 := (le_div_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr B.s.ok.2)).mp hs
    rw [mul_comm] at h2
    simp only [lhs,eval,Int.cast_natCast,Int.cast_one,← sub_eq_add_neg]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h2))
      (pow_nonneg (by linarith only [h1]) _)) (sq_nonneg _)
  · rw [val_diag]
    exact_mod_cast hb

end Barrier

end
end PackingStudy
