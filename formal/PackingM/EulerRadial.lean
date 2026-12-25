module

public import PackingM.Euler
public import PackingM.Gaussian

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ}
local notation "E" => Space d

open scoped SchwartzMap FourierTransform ContDiff Real
local notation "Test" => 𝓢(E,ℂ)

open SchwartzMap LineDeriv
open scoped RealInnerProductSpace

theorem each_derivative (x : E) (i : Fin d) {f : Test} {F G : ℝ → ℝ}
    (hf : ∀ y, f y = ↑(F (‖y‖^2))) (hg : ∀ s, HasDerivAt F (G s) s) :
    (∂_{e i} f) x = ((G (‖x‖^2) * (2*x i) : ℝ) : ℂ) := by
  have hn : HasDerivAt (fun r : ℝ => ‖x + r • e i‖^2) (2*x i) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x).norm_sq
    simpa [e,EuclideanSpace.inner_single_right] using h
  have hh := ((hg _).comp 0 hn).ofReal_comp
  rw [lineDerivOp_apply,lineDeriv]
  simp only [hf]
  simpa only [Function.comp_def,zero_smul,add_zero] using hh.deriv

theorem euler_values {f : Test} {F G : ℝ → ℝ}
    (hf : ∀ y, f y = ↑(F (‖y‖^2))) (hg : ∀ s, HasDerivAt F (G s) s) (x : E) :
    euler f x = ((2 * G (‖x‖^2) * ‖x‖^2 : ℝ) : ℂ) := by
  unfold euler
  rw [sum_apply]
  have h : (2 * G (‖x‖^2) * ‖x‖^2 : ℝ) = ∑ i, 2 * G (‖x‖^2) * (x i)^2 := by
    rw [← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  rw [h,Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [coord_apply,each_derivative x i hf hg]
  push_cast
  ring

end Certificate

end
end PackingM
