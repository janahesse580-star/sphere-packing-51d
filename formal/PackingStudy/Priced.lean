module

public import PackingStudy.Budget

@[expose] public section
set_option autoImplicit false

namespace PackingStudy.Budget
noncomputable section

open PackingBase PackingM

section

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

section

open PackingM.Certificate (euler fourier_euler euler_values)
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

section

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

section

namespace Certificate
variable {d : ℕ} (S : Certificate d)
local notation "E" => Space d

open MeasureTheory
open scoped Real ENNReal

def ratio : ℝ := S.cost / S.B 0

theorem ratio_pos : 0 < S.ratio := div_pos S.cost_pos S.b_zero_pos

open PackingM.Certificate (evenValue oddScaled)

/-- For d = 2k the complete pi factor cancels. -/
theorem even_bound {k : ℕ} (hd : d = 2*k) :
    SpherePackingConstant d ≤ ENNReal.ofReal (evenValue S.ratio S.a k) := by
  have : NeZero d := ⟨S.dim_pos.ne'⟩
  have hf : Module.finrank ℝ E = 2*k := by simp [Space,hd]
  have hb := S.witness_bound
  rw [InnerProductSpace.volume_ball_of_dim_even hf,hf,
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (div_pos S.cost_pos (mul_pos S.c₀_pos S.b_zero_pos)).le] at hb
  refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
  have ha := S.a_pos
  have hc : S.c₀ = (π/S.a)^k := by
    unfold c₀
    rw [show (d:ℝ)/2=(k:ℝ) by rw [hd,Nat.cast_mul,Nat.cast_ofNat]; ring,Real.rpow_natCast]
  have hp := Real.pi_pos
  have hB := S.b_zero_pos
  rw [hc,evenValue,ratio,show 2*k=k*2 by omega,pow_mul]
  simp only [div_pow,one_pow]
  rw [show (4:ℝ)^k=(2^k)^2 by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  field_simp

def oddValue (k : ℕ) :=
  S.cost / (S.c₀ * S.B 0) * ((1/2:ℝ)^d * (π^k * 2^(k+1) / (d.doubleFactorial:ℝ)))

theorem odd_bound {k : ℕ} (hd : d = 2*k+1) :
    SpherePackingConstant d ≤ ENNReal.ofReal (S.oddValue k) := by
  have hf : Module.finrank ℝ E = 2*k+1 := by simp [Space,hd]
  have hb := S.witness_bound
  rw [InnerProductSpace.volume_ball_of_dim_odd hf,show Module.finrank ℝ E = d by simp [Space],
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (div_pos S.cost_pos (mul_pos S.c₀_pos S.b_zero_pos)).le] at hb
  exact hb

theorem odd_value_pos (k : ℕ) : 0 < S.oddValue k := by
  have ha := S.cost_pos
  have hb := S.b_zero_pos
  have hc := S.c₀_pos
  have hn := Nat.doubleFactorial_pos d
  unfold oddValue
  positivity

/-- In odd dimension the square of the objective times pi is rational. -/
theorem odd_exact {k : ℕ} (hd : d = 2*k+1) :
    S.oddValue k ^ 2 * π = oddScaled S.ratio S.a d k := by
  have ha := S.a_pos
  have hp := Real.pi_pos
  have hB := S.b_zero_pos
  have hn := Nat.doubleFactorial_pos d
  unfold oddValue oddScaled ratio
  rw [mul_pow,div_pow,mul_pow,S.c₀_sq]
  have hpw (x : ℝ) : x^d=(x^k)^2*x := by
    rw [← pow_mul,← pow_succ,show d=k*2+1 by omega]
  rw [hpw (π/S.a),hpw (1/2),hpw S.a,pow_succ (2:ℝ) k,
    show (4:ℝ)^k=(2^k)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  simp only [div_pow,one_pow]
  field_simp

theorem odd_upper {k : ℕ} (hd : d = 2*k+1) {r : ℝ} (hr : 0 < r)
    (h : oddScaled S.ratio S.a d k < r^2 * piLo) : S.oddValue k < r := by
  have h1 := h.trans (mul_lt_mul_of_pos_left pi_lower (sq_pos_of_pos hr))
  rw [← S.odd_exact hd] at h1
  have h2 := (mul_lt_mul_iff_left₀ Real.pi_pos).mp h1
  nlinarith only [h2,hr]

theorem odd_lower {k : ℕ} (hd : d = 2*k+1) {r : ℝ} (hr : 0 < r)
    (h : r^2 * piHi < oddScaled S.ratio S.a d k) : r < S.oddValue k := by
  have h1 := (mul_lt_mul_of_pos_left pi_upper (sq_pos_of_pos hr)).trans h
  rw [← S.odd_exact hd] at h1
  have h2 := (mul_lt_mul_iff_left₀ Real.pi_pos).mp h1
  nlinarith only [h2,S.odd_value_pos k]

end Certificate

end

end
end PackingStudy.Budget
