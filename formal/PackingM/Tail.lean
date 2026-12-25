module

public import PackingM.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form
namespace Input
open scoped BigOperators

theorem exp_scaled_tail {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.exp x - ∑ i ∈ Finset.range k, x^i / i.factorial ≤
      (2/3:ℝ)^k * Real.exp (3/2*x) := by
  have h : HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul,div_eq_inv_mul]
      using NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) x
  apply le_of_tendsto ((hasSum_nat_add_iff' k).mpr h).tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  have j : ∑ i ∈ Finset.range m, (3/2*x)^(i+k) / (i+k).factorial ≤ Real.exp (3/2*x) := by
    have t := Real.sum_le_exp_of_nonneg (show 0 ≤ 3/2*x by positivity) (k+m)
    rw [Finset.sum_range_add] at t
    apply le_trans _ t
    apply le_add_of_nonneg_of_le (Finset.sum_nonneg (fun i _ => by positivity))
    exact (Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm i k])).le
  apply le_trans _ (mul_le_mul_of_nonneg_left j (by positivity : (0:ℝ) ≤ (2/3)^k))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    x^(i+k) / (i+k).factorial = (2/3:ℝ)^(i+k) * ((3/2*x)^(i+k) / (i+k).factorial) := by
      rw [← mul_div_assoc,← mul_pow,show (2:ℝ)/3*(3/2*x)=x by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)) (by positivity)

def epsilon : ℝ := (2/3:ℝ)^270 * 3^75
def epsF := (((Form.num 2).frac 3).pow 270).mul ((Form.num 3).pow 75)

theorem eps_eval (v : ℝ) : eval v epsF = epsilon := by
  simp only [epsF,eval,Int.cast_ofNat,Nat.cast_ofNat,epsilon]

theorem epsilon_small : epsilon < 1 := by
  rw [epsilon,show 270=135+135 by decide,pow_add]
  norm_num

theorem relative_exp {t : Form} {v : ℝ} (hv : 0 ≤ eval v t) (hb : eval v t ≤ 150) :
    (1-epsilon)*Real.exp (eval v t) ≤ eval v (expAux t 0 270) := by
  have h := expAux_series t v 0 270
  simp only [pow_zero, Nat.factorial_zero,Nat.cast_one,div_one,one_mul,zero_add] at h
  rw [h]
  generalize eval v t = x at *
  have he : Real.exp (x/2) ≤ (3:ℝ)^75 := by
    refine (Real.exp_le_exp.mpr (show x/2 ≤ (75:ℕ)*(1:ℝ) by norm_num; linarith)).trans ?_
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have ht := exp_scaled_tail hv 270
  rw [show (3:ℝ)/2*x=x/2+x by ring,Real.exp_add,← mul_assoc] at ht
  have hq : (2/3:ℝ)^270 * Real.exp (x/2) ≤ epsilon :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hf := ht.trans (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)
  linarith only [hf]

end Input

end
end PackingM
