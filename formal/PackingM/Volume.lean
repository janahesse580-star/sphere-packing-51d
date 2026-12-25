module

public import PackingM.Pi
public import PackingM.Witness
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)
local notation "E" => Space d

open MeasureTheory
open scoped Real ENNReal

def ratio : ℝ := S.cost / S.B 0

theorem ratio_pos : 0 < S.ratio := div_pos S.cost_pos S.b_zero_pos

def evenValue (T a : ℝ) (k : ℕ) := T * (a/4)^k / (k.factorial : ℝ)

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

def oddScaled (T a : ℝ) (d k : ℕ) :=
  T^2 * a^d / ((4:ℝ)^k * (d.doubleFactorial:ℝ)^2)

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
end PackingM
