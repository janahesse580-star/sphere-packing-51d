module

public import PackingBase.Rapid
public import PackingM.Certificate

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

def gaussian (x : E) := Real.exp (-S.a * ‖x‖^2)

def slope : E →L[ℝ] (E →L[ℝ] ℝ) := (-S.a:ℝ) • ((2:ℕ) • innerSL ℝ)

theorem gaussian_smooth : ContDiff ℝ ∞ S.gaussian := by
  unfold gaussian
  exact (ContDiff.mul (contDiff_const (c:=(-S.a:ℝ))) (contDiff_id.norm_sq ℝ)).exp

theorem gaussian_diff : fderiv ℝ S.gaussian = fun x => S.gaussian x • S.slope x := by
  funext x
  exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-S.a:ℝ)).exp).fderiv

theorem gaussian_decay : RapidDecay.Rapid S.gaussian 0 := by
  intro k
  refine ⟨Real.exp 2 * k.factorial,fun x => ?_⟩
  rw [norm_iteratedFDeriv_zero,gaussian,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hx : 1+‖x‖ ≤ 2+S.a*‖x‖^2 := by
    nlinarith only [sq_nonneg (‖x‖-1),mul_le_mul_of_nonneg_right S.a_ge (sq_nonneg ‖x‖)]
  have ha := S.a_pos
  have hh := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 2+S.a*‖x‖^2) k
  rw [div_le_iff₀ (by positivity)] at hh
  calc
    _ ≤ (Real.exp (2+S.a*‖x‖^2) * k.factorial) * Real.exp (-S.a*‖x‖^2) :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hx k).trans hh)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_right_comm,← Real.exp_add,show 2+S.a*‖x‖^2 + -S.a*‖x‖^2 = 2 by ring]

def realGauss : 𝓢(E,ℝ) := RapidDecay.toSchwartz S.gaussian S.gaussian_smooth
  (RapidDecay.all S.gaussian_smooth S.gaussian_decay S.slope.hasTemperateGrowth S.gaussian_diff)

def base : 𝓢(E,ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM S.realGauss

theorem base_apply (x : E) : S.base x = (S.gaussian x : ℂ) := rfl

def c₀ : ℝ := (π/S.a)^((d:ℝ)/2)
def b₀ : ℝ := π^2/S.a

theorem c₀_pos : 0 < S.c₀ := by have ha := S.a_pos; unfold c₀; positivity
theorem b₀_pos : 0 < S.b₀ := by have ha := S.a_pos; unfold b₀; positivity

theorem c₀_sq : S.c₀^2 = (π/S.a)^d := by
  have ha := S.a_pos
  rw [c₀,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast] 

theorem base_fourier (y : E) :
    (𝓕 S.base) y = (↑(S.c₀ * Real.exp (-(S.b₀ * ‖y‖^2))) : ℂ) := by
  rw [SchwartzMap.fourier_coe]
  have he : (⇑S.base) = (fun x : E => Complex.exp (-(S.a:ℂ) * (‖x‖:ℂ)^2)) := by
    ext1 x
    simp [base_apply,gaussian,Complex.ofReal_exp]
  have ha := S.a_pos
  rw [he,fourier_gaussian_innerProductSpace (b:=(S.a:ℂ)) (by simpa),
      show Module.finrank ℝ E = d by simp [Space],c₀,b₀,Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2
  ring

end Certificate

end
end PackingM
