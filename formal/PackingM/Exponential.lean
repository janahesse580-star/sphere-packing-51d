module

public import PackingM.Input
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form

namespace Input

/-- The first n terms, starting at k, factored by X^k/k!. -/
def expAux (s : Form) (k : ℕ) : ℕ → Form
  | 0 => Form.num 0
  | n+1 => (Form.num 1).add ((s.frac (k+1)).mul (expAux s (k+1) n))


theorem expAux_series (s : Form) (x : ℝ) (k n : ℕ) :
    (eval x s)^k / k.factorial * eval x (expAux s k n) =
      ∑ i ∈ Finset.range n, (eval x s)^(k+i) / (k+i).factorial := by
  induction n generalizing k with
  | zero => simp [expAux, eval]
  | succ n ih =>
    have hr : (eval x s)^k / k.factorial * (eval x s / (↑(k+1) : ℝ)) =
        (eval x s)^(k+1) / (k+1).factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_mul_div_comm, mul_comm (↑(k+1) : ℝ)]
    rw [expAux, eval, eval, Int.cast_one, eval, eval, mul_add, mul_one,
        ← mul_assoc,hr,ih, Finset.sum_range_succ', Nat.add_zero,add_comm]
    apply congrArg (· + (eval x s)^k/k.factorial)
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+i=k+(i+1) by omega]

theorem expAux_bounds {s : Form} {x : ℝ} (hx : 0 ≤ eval x s) (n : ℕ) :
    0 ≤ eval x (expAux s 0 n) ∧ eval x (expAux s 0 n) ≤ Real.exp (eval x s) := by
  have h := expAux_series s x 0 n
  simp only [pow_zero, Nat.factorial_zero,Nat.cast_one,div_one,one_mul,zero_add] at h
  rw [h]
  exact ⟨Finset.sum_nonneg (fun _ _ => by positivity), Real.sum_le_exp_of_nonneg hx n⟩


end Input

end
end PackingM
