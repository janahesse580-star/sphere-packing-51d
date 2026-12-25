module

public import PackingM.EulerRadial

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)
local notation "E" => Space d

open scoped SchwartzMap FourierTransform ContDiff Real
local notation "Test" => 𝓢(E,ℂ)

/-- The one shared polynomial in the negative of the Euler operator,
applied to the base Schwartz Gaussian. -/
def applyChain : List ℤ → Test
  | [] => 0
  | a::as => (a:ℂ) • S.base + (-1:ℂ) • euler (applyChain as)

theorem space_chain (w : List ℤ) (x : E) :
    S.applyChain w x = ↑(basisPoly 1 S.a (chain 0 2 w) (‖x‖^2)) := by
  induction w generalizing x with
  | nil => simp [applyChain,chain,basisPoly,horner]
  | cons a as ih =>
    rw [applyChain,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      euler_values ih (basisDeriv _ _ _),base_apply,gaussian,chain,advance_basis]
    rw [show (-S.a)*‖x‖^2 = -(S.a*‖x‖^2) by ring]
    push_cast
    ring

theorem frequency_chain (w : List ℤ) (x : E) :
    (𝓕 (S.applyChain w)) x = ↑(basisPoly S.c₀ S.b₀ (chain d (-2) w) (‖x‖^2)) := by
  induction w generalizing x with
  | nil => simp [applyChain,chain,basisPoly,horner]
  | cons a as ih =>
    rw [applyChain,FourierTransform.fourier_add,FourierTransform.fourier_smul,
      FourierTransform.fourier_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      fourier_euler,ih,euler_values ih (basisDeriv _ _ _),S.base_fourier,chain,advance_basis]
    push_cast
    ring

end Certificate

end
end PackingM
