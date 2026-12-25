module

public import PackingBase.Encoded

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

/-- Exact, unreduced rational scaling avoids any need to compute gcds. -/
structure Enc where
  value : ℤ
  mass : ℕ
  den : ℕ

namespace Enc

def var (n : ℕ) : Enc := ⟨n, 1, 1⟩
def num (z : ℤ) : Enc := ⟨z,z.natAbs,1⟩
def neg (a : Enc) : Enc := ⟨-a.value,a.mass,a.den⟩
def add (a b : Enc) : Enc :=
  ⟨a.value*b.den+b.value*a.den,a.mass*b.den+b.mass*a.den,a.den*b.den⟩
def mul (a b : Enc) : Enc := ⟨a.value*b.value,a.mass*b.mass,a.den*b.den⟩
def pow (a : Enc) (k : ℕ) : Enc := ⟨a.value^k,a.mass^k,a.den^k⟩
def frac (a : Enc) (k : ℕ) : Enc :=
  if k = 0 then num 0 else ⟨a.value,a.mass,a.den*k⟩

def Sound (n : ℕ) (x a : ℝ) (s : Enc) : Prop :=
  0 < s.den ∧ Rep n x (a*s.den) s.value s.mass

namespace Sound
variable {n : ℕ} {x a b : ℝ} {s t : Enc}

theorem var (n : ℕ) (x : ℝ) : Sound n x x (Enc.var n) := by
  simpa [Sound,Enc.var] using Rep.variable_rep n x

theorem num (n : ℕ) (x : ℝ) (z : ℤ) : Sound n x z (Enc.num z) := by
  simpa [Sound,Enc.num] using Rep.integer n x z

theorem neg (hs : Sound n x a s) : Sound n x (-a) s.neg := by
  exact ⟨hs.1, by simpa only [Enc.neg,neg_mul] using hs.2.neg⟩

theorem add (hs : Sound n x a s) (ht : Sound n x b t) : Sound n x (a+b) (s.add t) := by
  refine ⟨Nat.mul_pos hs.1 ht.1, ?_⟩
  dsimp only [Enc.add]
  rw [Nat.cast_mul, show (a+b)*((s.den:ℝ)*t.den) = a*s.den*t.den+b*t.den*s.den by ring]
  exact (hs.2.mul (Rep.numeral _ _ _)).add (ht.2.mul (Rep.numeral _ _ _))

theorem mul (hs : Sound n x a s) (ht : Sound n x b t) : Sound n x (a*b) (s.mul t) := by
  refine ⟨Nat.mul_pos hs.1 ht.1, ?_⟩
  dsimp only [Enc.mul]
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact hs.2.mul ht.2

theorem pow (hs : Sound n x a s) (k : ℕ) : Sound n x (a^k) (s.pow k) := by
  refine ⟨Nat.pow_pos hs.1, ?_⟩
  dsimp only [Enc.pow]
  rw [Nat.cast_pow, ← mul_pow]
  exact hs.2.pow k

theorem frac (hs : Sound n x a s) (k : ℕ) : Sound n x (a/k) (s.frac k) := by
  unfold Enc.frac
  split
  next h => simpa [h] using num n x 0
  next h =>
    refine ⟨Nat.mul_pos hs.1 (Nat.pos_of_ne_zero h), ?_⟩
    dsimp only
    have e : (k:ℝ) ≠ 0 := by exact_mod_cast h
    rw [Nat.cast_mul, mul_comm (s.den:ℝ), ← mul_assoc, div_mul_cancel₀ _ e]
    exact hs.2

theorem zero (hs : Sound n x a s) (hz : s.value = 0) (hm : s.mass < n) : a = 0 :=
  (mul_eq_zero.mp (hs.2.zero_of_code hz hm)).resolve_right
    (Nat.cast_ne_zero.mpr hs.1.ne')

end Sound
end Enc

end
end PackingBase
