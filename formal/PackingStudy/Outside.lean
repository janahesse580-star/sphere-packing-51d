module

public import PackingStudy.Covered
public import PackingM.Powers

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

open Form
namespace Annulus

/-- Left and right endpoints are rational. The same map handles each
paid annulus and each maximal gap. -/
def segment (l r : PosRat) := l.form.add ((r.form.add l.form.neg).mul var)

theorem exists_arg {l r : PosRat} {x : ℝ} (hl : l.val ≤ x) (hr : x ≤ r.val) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ eval u (segment l r) = x := by
  rcases (hl.trans hr).eq_or_lt with he | he
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    simp only [segment,eval,PosRat.ev,mul_zero,add_zero]
    exact le_antisymm hl (hr.trans_eq he.symm)
  have hp := sub_pos.mpr he
  refine ⟨(x-l.val)/(r.val-l.val),div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (by linarith),?_⟩
  simp only [segment,eval,PosRat.ev,← sub_eq_add_neg]
  rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]

def residual (D : Input) (x : ℝ) :=
  Real.exp (-x) * D.A x + D.g.val * D.ang.diag (x / D.a)

theorem transfer {x f k y : ℝ} (h : f ≤ Real.exp x * (y-k)) :
    Real.exp (-x) * f + k ≤ y := by
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hh
  exact add_le_of_le_sub_right hh

variable (D : Input)

def outerGap (l r : PosRat) := (D.aF (segment l r)).neg
def outerPaid (l r y : PosRat) :=
  let h := (r.form.add l.form.neg).mul var
  let u := Input.expAux l.form 0 440
  let v := Input.expAux h 0 56
  (y.form.mul (u.mul v)).add (D.aF (segment l r)).neg

def lastRay (l : PosRat) := (D.aF (l.form.add var)).neg

theorem off {x : ℝ} (h : D.ang.W (x / D.a) = 0) :
    D.g.val * D.ang.diag (x / D.a) = 0 := by simp [Shape.diag,h]

theorem inactive {p : ℕ} (hp : 0 < p) (hw : D.ang.W = profile D.R p)
    (x : ℝ) (hx : D.a*D.R ≤ x) : D.ang.W (x / D.a) = 0 := by
  rw [hw]
  apply profile_zero hp
  rwa [le_div_iff₀ (Nat.cast_pos.mpr D.a_pos),mul_comm]

theorem gap {l r : PosRat} (hw : ∀ x, l.val ≤ x → D.ang.W (x / D.a) = 0)
    (h : OnInterval (outerGap D l r)) :
    ∀ x, l.val ≤ x → x ≤ r.val → residual D x ≤ 0 := by
  intro x hl hr
  obtain ⟨u,hu,hv,he⟩ := exists_arg hl hr
  have ht := h u hu hv
  rw [outerGap,eval,Input.a_ev,he] at ht
  rw [residual,off D (hw x hl),add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonneg.mp ht)

theorem paid {l r y : PosRat} (hw : ∀ x, l.val ≤ x → D.ang.W (x / D.a) = 0)
    (h : OnInterval (outerPaid D l r y)) :
    ∀ x, l.val ≤ x → x ≤ r.val → residual D x ≤ y.val := by
  intro x hl hr
  obtain ⟨u,hu,hv,he⟩ := exists_arg hl hr
  let a := (r.form.add l.form.neg).mul var
  have ha : eval u a = x-l.val := by
    rw [segment,eval,l.ev] at he
    unfold a
    linarith only [he]
  have ht := h u hu hv
  simp only [outerPaid,eval,y.ev,Input.a_ev,he,← sub_eq_add_neg,sub_nonneg] at ht
  have h1 := Input.expAux_bounds (s:=l.form) (x:=u) (by rw [l.ev]; exact l.pos.le) 440
  have h2 := Input.expAux_bounds (s:=a) (x:=u) (by rw [ha]; exact sub_nonneg.mpr hl) 56
  rw [l.ev] at h1
  rw [ha] at h2
  have hb := mul_le_mul h1.2 h2.2 h2.1 (Real.exp_pos _).le
  rw [← Real.exp_add,add_sub_cancel] at hb
  rw [residual]
  apply transfer
  rw [off D (hw x hl),sub_zero,mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left hb y.pos.le)

theorem tail {l : PosRat} (hw : ∀ x, l.val ≤ x → D.ang.W (x / D.a) = 0)
    (h : OnRay (lastRay D l)) :
    ∀ x, l.val ≤ x → residual D x ≤ 0 := by
  intro x hx
  have ht := h (x-l.val) (sub_nonneg.mpr hx)
  rw [lastRay,eval,Input.a_ev,eval,l.ev,eval,add_sub_cancel] at ht
  rw [residual,off D (hw x hx),add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonneg.mp ht)

end Annulus

end
end PackingStudy
