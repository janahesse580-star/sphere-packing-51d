module

public import PackingM.Dyadic

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
/-- Algebraic remainder for the reciprocal square root. Both the expansion
point and the input are at least one. No numerical derivatives are trusted. -/
theorem rootTaylor {x c : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ c) :
    |1/Real.sqrt x - ((3*(1/Real.sqrt c)^5/8*(x-c) -
      (1/Real.sqrt c)^3/2)*(x-c) + 1/Real.sqrt c)| ≤ |x-c|^3/2 := by
  have f (u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
      |1/u - ((3*(1/v)^5/8*(u^2-v^2) - (1/v)^3/2)*(u^2-v^2) + 1/v)| ≤
        |u^2-v^2|^3/2 := by
    have pu : 0 < u := by linarith
    have pv : 0 < v := by linarith
    let m := (3*u^2 + 9*u*v + 8*v^2)/(8*u*v^5*(u+v)^3)
    have hm : 0 ≤ m := by unfold m; positivity
    have hb : m ≤ 1/2 := by
      have h : 2 ≤ u*v^5*(u+v) := by
        have hp : 1 ≤ u*v^5 := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hv)
        exact (show 2 ≤ u+v by linarith).trans (le_mul_of_one_le_left (by positivity) hp)
      unfold m
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      calc
        _ ≤ (8*(u+v)^2)*2 := by nlinarith [mul_pos pu pv]
        _ ≤ (8*(u+v)^2)*(u*v^5*(u+v)) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have e : 1/u - ((3*(1/v)^5/8*(u^2-v^2) - (1/v)^3/2)*(u^2-v^2) + 1/v) =
        -(u^2-v^2)^3 * m := by
      unfold m
      field_simp
      ring
    rw [e,abs_mul,abs_neg,abs_pow,abs_of_nonneg hm,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hu : 1 ≤ Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hv : 1 ≤ Real.sqrt c := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc
  have h := f _ _ hu hv
  rwa [Real.sq_sqrt (by linarith : 0 ≤ x),Real.sq_sqrt (by linarith : 0 ≤ c)] at h

end Dyadic

end
end PackingM
