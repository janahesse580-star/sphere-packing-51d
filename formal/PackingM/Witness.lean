module

public import PackingM.ApplyChain
public import PackingM.Unrestricted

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

open scoped ENNReal
open MeasureTheory

def witness : Test := ((S.den:ℂ)⁻¹) • S.applyChain S.weights

theorem witness_space (x : E) : S.witness x = (S.radial (‖x‖^2) : ℂ) := by
  rw [witness,smul_apply,smul_eq_mul,S.space_chain,basisPoly,radial,S.expandA]
  push_cast
  ring

def transform (x : E) := S.c₀ * Real.exp (-(S.b₀ * ‖x‖^2)) * S.B (S.b₀ * ‖x‖^2)

theorem witness_frequency (x : E) : (𝓕 S.witness) x = (S.transform x : ℂ) := by
  rw [witness,FourierTransform.fourier_smul,smul_apply,smul_eq_mul,S.frequency_chain,
    basisPoly,transform,S.expandB]
  push_cast
  ring

theorem witness_nonneg (x : E) : 0 ≤ ((𝓕 S.witness) x).re := by
  rw [S.witness_frequency,Complex.ofReal_re,transform]
  exact mul_nonneg (mul_pos S.c₀_pos (Real.exp_pos _)).le
    (S.freq_pos _ (mul_nonneg S.b₀_pos.le (sq_nonneg _)))

theorem witness_origin : ((𝓕 S.witness) 0).re = S.c₀ * S.B 0 := by
  rw [S.witness_frequency,Complex.ofReal_re]
  simp [transform]

theorem witness_bound :
    SpherePackingConstant d ≤ ENNReal.ofReal (S.cost / (S.c₀ * S.B 0)) *
      volume (Metric.ball (0 : E) (1 / 2)) := by
  have h := mul_pos S.c₀_pos S.b_zero_pos
  have h1 : ∀ x, (S.witness x).re = S.radial (‖x‖^2) := by
    intro x; rw [S.witness_space,Complex.ofReal_re]
  have h2 : ∀ x, ↑(𝓕 S.witness x).re = 𝓕 S.witness x := by
    intro x; rw [S.witness_frequency,Complex.ofReal_re]
  have h3 : 0 < (𝓕 S.witness 0).re := by rw [S.witness_origin]; exact h
  have hb := S.unrestricted h1 h2 S.witness_nonneg h3
  rw [S.witness_origin] at hb
  rw [ENNReal.ofReal_div_of_pos h]
  exact hb

end Certificate

end
end PackingM
