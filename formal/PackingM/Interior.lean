module

public import PackingM.Cube

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
open PackingBase Mixed

theorem ratio_exists {u v : ℝ} (hv : 0 ≤ v) (hle : v ≤ u) :
    ∃ t, UnitArg t ∧ u*t = v := by
  rcases (hv.trans hle).eq_or_lt with hu | hu
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero];linarith⟩
  exact ⟨v/u,⟨div_nonneg hv hu.le,(div_le_one hu).mpr hle⟩,mul_div_cancel₀ _ hu.ne'⟩

theorem factor_box {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 19/13) : ∃ r v w, UnitArg r ∧ UnitArg v ∧ UnitArg w ∧
      a = arg r ∧ b = arg (r*v) ∧ c = arg (r*v*w) := by
  let t (x : ℝ) := (19-13*x)/6
  have h : 0 ≤ t c := by unfold t;linarith
  have hy : t c ≤ t b := by unfold t;linarith
  have hx : t b ≤ t a := by unfold t;linarith
  obtain ⟨v,hv,ev⟩ := ratio_exists (h.trans hy) hx
  obtain ⟨w,hw,ew⟩ := ratio_exists h hy
  have e (x : ℝ) : x = arg (t x) := by unfold arg t;ring
  refine ⟨t a,v,w,⟨(h.trans hy).trans hx,by unfold t;linarith⟩,hv,hw,e a,?_,?_⟩
  · rw [ev]; exact e b
  rw [ev,ew]; exact e c

theorem profile_arg (p : ℕ) {r : ℝ} (hr : UnitArg r) :
    profile (19/13) p (arg r) = r^p := by
  rw [profile_active p (show arg r ≤ 19/13 by unfold arg;linarith only [hr.1])]
  congr 1
  unfold arg
  ring

theorem factor_value (A : Shape) {p h : ℕ}
    (hp : A.W = profile (19/13) p) (hh : A.U = profile (19/13) h)
    {r v w : ℝ} (hr : UnitArg r) (hv : UnitArg v) (hw : UnitArg w) :
    A.amount (arg r) (arg (r*v)) (arg (r*v*w)) =
      r^p * (r*v)^p * compact A.T.phi p h r v w := by
  have hs := unit_mul hr hv
  have ht := unit_mul hs hw
  rw [Shape.amount,A.corner_comm (arg (r*v*w))]
  simp only [Shape.corner,hp,hh,profile_arg _ hr,profile_arg _ hs,profile_arg _ ht,compact,mul_pow]
  ring

theorem interior (A : Shape) {p h : ℕ}
    (hp : A.W = profile (19/13) p) (hh : A.U = profile (19/13) h)
    (H : Box.unit.Covers (Target (compact A.T.phi p h))) : A.Interior (19/13) := by
  intro a b c ha hab hbc hc
  obtain ⟨r,v,w,hr,hv,hw,rfl,rfl,rfl⟩ := factor_box ha hab hbc hc
  rw [factor_value A hp hh hr hv hw]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hr.1 _)
    (pow_nonneg (unit_mul hr hv).1 _)) (all_unit H hr hv hw)

#print axioms interior

end Dyadic

end
end PackingM
