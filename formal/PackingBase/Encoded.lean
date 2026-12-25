module

public import PackingBase.Digits

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

open Polynomial

/-- The evaluation at base n and a bound for the sum of the absolute
coefficients. We track the positive and negative parts in the proof only. -/
def Rep (n : ℕ) (x a : ℝ) (z : ℤ) (h : ℕ) : Prop :=
  ∃ p q : ℕ[X], p.eval 1 + q.eval 1 = h ∧
    (↑(p.eval n) : ℤ) - ↑(q.eval n) = z ∧
    p.eval₂ (Nat.castRingHom ℝ) x - q.eval₂ (Nat.castRingHom ℝ) x = a

namespace Rep
variable {n h k : ℕ} {x a b : ℝ} {u v : ℤ}

theorem zero_of_code (r : Rep n x a u h) (hu : u = 0) (hh : h < n) : a = 0 := by
  obtain ⟨p,q,h1,h2,h3⟩ := r
  have he : p.eval n = q.eval n := by omega
  have eq := NatPoly.unique (by omega : p.eval 1 < n) (by omega : q.eval 1 < n) he
  rw [← h3,eq,sub_self]

theorem variable_rep (n : ℕ) (x : ℝ) : Rep n x x n 1 := by
  refine ⟨X,0,?_⟩
  simp

theorem numeral (n : ℕ) (x : ℝ) (k : ℕ) : Rep n x k k k := by
  refine ⟨C k,0,?_⟩
  simp

theorem neg (r : Rep n x a u h) : Rep n x (-a) (-u) h := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := r
  refine ⟨q,p,add_comm _ _,?_,?_⟩ <;> ring

theorem integer (n : ℕ) (x : ℝ) (k : ℤ) : Rep n x k k k.natAbs := by
  cases k with
  | ofNat k => simpa using numeral n x k
  | negSucc k =>
    rw [show (Int.negSucc k).natAbs = k+1 by rfl]
    simpa [Int.negSucc_eq] using (numeral n x (k+1)).neg

theorem add (r : Rep n x a u h) (s : Rep n x b v k) : Rep n x (a+b) (u+v) (h+k) := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := r
  obtain ⟨f,g,rfl,rfl,rfl⟩ := s
  refine ⟨p+f,q+g,?_,?_,?_⟩ <;> simp only [eval_add,eval₂_add,Nat.cast_add] <;> ring

theorem mul (r : Rep n x a u h) (s : Rep n x b v k) : Rep n x (a*b) (u*v) (h*k) := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := r
  obtain ⟨f,g,rfl,rfl,rfl⟩ := s
  refine ⟨p*f+q*g,p*g+q*f,?_,?_,?_⟩ <;>
    simp only [eval_add,eval₂_add,eval_mul,eval₂_mul,Nat.cast_add,Nat.cast_mul] <;> ring

theorem pow (r : Rep n x a u h) (j : ℕ) : Rep n x (a^j) (u^j) (h^j) := by
  induction j with
  | zero => simpa using numeral n x 1
  | succ j ih => simpa only [pow_succ] using ih.mul r

end Rep

end
end PackingBase
