module

public import PackingStudy.Code

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

open Harmonic

namespace Annulus

private theorem side {x y z a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hu : a*x^2 ≤ r)
    (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x) (hz : 1 ≤ z)
    (h : x^2-y^2 ≤ 1) :
    cosv z x y ≤ 1 - a/(2*r) := by
  have h1 : x*(x-y) ≤ 1 := by nlinarith only [h,mul_nonneg hy.le (sub_nonneg.mpr hxy)]
  have h2 : (x-y)^2 ≤ 1 := by nlinarith only [h1,mul_nonneg hy.le (sub_nonneg.mpr hxy)]
  have h3 : x^2*(1-(x-y)^2) ≥ x*y := by
    have h4 := mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hxy)) (sub_nonneg.mpr h1)
    linarith only [show x*(x-y)*(1-x*(x-y)) = x^2*(1-(x-y)^2) - x*y by ring,h4]
  have h4 := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h2)
  have h5 : 1 ≤ z^2 := by nlinarith only [hz]
  have h6 := mul_le_mul_of_nonneg_left h5 hr.le
  have h7 := mul_le_mul_of_nonneg_left h3 ha.le
  rw [cosv,div_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [h4,h6,h7]

theorem angle {x y z a l r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hw : r-l ≤ a)
    (hx : 0 < x) (hy : 0 < y) (hz : 1 ≤ z)
    (hx' : l ≤ a*x^2 ∧ a*x^2 ≤ r) (hy' : l ≤ a*y^2 ∧ a*y^2 ≤ r) :
    cosv z x y ≤ 1 - a/(2*r) := by
  rcases le_total y x with h | h
  · apply side ha hr hx'.2 hx hy h hz
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [hx'.2,hy'.1,hw]
  · rw [show cosv z x y = cosv z y x by rw [cosv,cosv,add_comm (x^2),mul_right_comm (2:ℝ)]]
    apply side ha hr hy'.2 hy hx h hz
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [hy'.2,hx'.1,hw]

theorem count {d n c : ℕ} {a l r : ℝ} (h : CodeBound d (1-a/(2*r)) c)
    (hd : n ≤ d) (hn : 0 < n) (ha : 0 < a) (hr : 0 < r)
    (hw : r-l ≤ a)
    {I : Type} (w : Finset I) (z : I → Space n)
    (hz : ∀ i ∈ w, 1 ≤ ‖z i‖)
    (hp : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → 1 ≤ ‖z i - z j‖)
    (hb : ∀ i ∈ w, l ≤ a*‖z i‖^2 ∧ a*‖z i‖^2 ≤ r) : w.card ≤ c := by
  apply h.lower hd w (fun i => unit hn (z i)) (fun i => unit_rad hn (z i))
  intro i hi j hj hij
  have hi' : 0 < ‖z i‖ := zero_lt_one.trans_le (hz i hi)
  have hj' : 0 < ‖z j‖ := zero_lt_one.trans_le (hz j hj)
  have hix := norm_pos_iff.mp hi'
  have hjx := norm_pos_iff.mp hj'
  rw [unit,unit,ite_eq_right hix,ite_eq_right hjx,direction_cos]
  exact ⟨cos_bound hix hjx,angle ha hr hw hi' hj' (hp i hi j hj hij) (hb i hi) (hb j hj)⟩

end Annulus

end
end PackingStudy
