module

public import PackingBase.Cosine
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

open Polynomial

/-! Exact verification via evaluation at one large integer. For p,q with
nonnegative integral coefficients, evaluating at 1 bounds each digit.
At any larger base, the coefficients of p can be recovered successively
from p(base). No bit-level or primality assumptions enter this argument. -/

namespace NatPoly

theorem split_eval (p : ℕ[X]) (n : ℕ) :
    p.eval n = p.divX.eval n * n + p.coeff 0 := by
  have h := congrArg (Polynomial.eval n) (divX_mul_X_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C] using h.symm

theorem cut {p : ℕ[X]} {n : ℕ} (h : p.eval 1 < n) :
    p.coeff 0 < n ∧ p.divX.eval 1 < n := by
  rw [split_eval, mul_one] at h
  omega

theorem digit {p q : ℕ[X]} {n : ℕ} (hp : p.eval 1 < n) (hq : q.eval 1 < n)
    (he : p.eval n = q.eval n) : p.coeff 0 = q.coeff 0 ∧ p.divX.eval n = q.divX.eval n := by
  rw [split_eval p, split_eval q] at he
  have h0 := (cut hp).1
  have h1 := (cut hq).1
  have hr := congrArg (· % n) he
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1] at hr
  refine ⟨hr, ?_⟩
  rw [hr] at he
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_right_cancel he)

theorem unique {p q : ℕ[X]} {n : ℕ} (hp : p.eval 1 < n) (hq : q.eval 1 < n)
    (he : p.eval n = q.eval n) : p = q := by
  ext i
  induction i generalizing p q with
  | zero => exact (digit hp hq he).1
  | succ i ih =>
    rw [← coeff_divX, ← coeff_divX]
    exact ih (cut hp).2 (cut hq).2 (digit hp hq he).2

end NatPoly

end
end PackingBase
