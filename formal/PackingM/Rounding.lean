module

public import PackingM.Dyadic

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
def d1 (a0 b0 : ℕ) :=
  (a0 ⊠ b0 ⊞ B ⊠ (1 ⊠ B ⊞ S) ⊟ B ⊠ (a0 ⊞ b0)) ⊘ S

theorem d1_val {a0 b0 : ℕ} (ok : 0 < d1 a0 b0) :
    |val a0*val b0 - val (d1 a0 b0)| ≤ tick := by
  have h := floor_val (a:=a0*b0+B*(1*B+S)) (b:=B*(a0+b0)) ok
  have eq : ((((a0*b0+B*(1*B+S) : ℕ):ℝ) - ((B*(a0+b0) : ℕ):ℝ))/(S:ℝ)^2 - (B:ℝ)/S) =
      val a0*val b0 := by
    simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have hp := sr
    field_simp
    ring
  rw [eq] at h
  exact h

def d2 (a0 b0 a1 b1 : ℕ) :=
  (a0 ⊠ b0 ⊞ a1 ⊠ b1 ⊞ B ⊠ (2 ⊠ B ⊞ S) ⊟ B ⊠ (a0 ⊞ b0 ⊞ a1 ⊞ b1)) ⊘ S

theorem d2_val {a0 b0 a1 b1 : ℕ} (ok : 0 < d2 a0 b0 a1 b1) :
    |val a0*val b0 + val a1*val b1 - val (d2 a0 b0 a1 b1)| ≤ tick := by
  have h := floor_val (a:=a0*b0+a1*b1+B*(2*B+S)) (b:=B*(a0+b0+a1+b1)) ok
  have eq : ((((a0*b0+a1*b1+B*(2*B+S) : ℕ):ℝ) - ((B*(a0+b0+a1+b1) : ℕ):ℝ))/(S:ℝ)^2 - (B:ℝ)/S) =
      val a0*val b0 + val a1*val b1 := by
    simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hp := sr
    field_simp
    ring
  rw [eq] at h
  exact h

def d3 (a0 b0 a1 b1 a2 b2 : ℕ) :=
  (a0 ⊠ b0 ⊞ a1 ⊠ b1 ⊞ a2 ⊠ b2 ⊞ B ⊠ (3 ⊠ B ⊞ S) ⊟ B ⊠ (a0 ⊞ b0 ⊞ a1 ⊞ b1 ⊞ a2 ⊞ b2)) ⊘ S

theorem d3_val {a0 b0 a1 b1 a2 b2 : ℕ} (ok : 0 < d3 a0 b0 a1 b1 a2 b2) :
    |val a0*val b0 + val a1*val b1 + val a2*val b2 - val (d3 a0 b0 a1 b1 a2 b2)| ≤ tick := by
  have h := floor_val (a:=a0*b0+a1*b1+a2*b2+B*(3*B+S)) (b:=B*(a0+b0+a1+b1+a2+b2)) ok
  have eq : ((((a0*b0+a1*b1+a2*b2+B*(3*B+S) : ℕ):ℝ) - ((B*(a0+b0+a1+b1+a2+b2) : ℕ):ℝ))/(S:ℝ)^2 - (B:ℝ)/S) =
      val a0*val b0 + val a1*val b1 + val a2*val b2 := by
    simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hp := sr
    field_simp
    ring
  rw [eq] at h
  exact h

def d4 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) :=
  (a0 ⊠ b0 ⊞ a1 ⊠ b1 ⊞ a2 ⊠ b2 ⊞ a3 ⊠ b3 ⊞ B ⊠ (4 ⊠ B ⊞ S) ⊟ B ⊠ (a0 ⊞ b0 ⊞ a1 ⊞ b1 ⊞ a2 ⊞ b2 ⊞ a3 ⊞ b3)) ⊘ S

theorem d4_val {a0 b0 a1 b1 a2 b2 a3 b3 : ℕ} (ok : 0 < d4 a0 b0 a1 b1 a2 b2 a3 b3) :
    |val a0*val b0 + val a1*val b1 + val a2*val b2 + val a3*val b3 - val (d4 a0 b0 a1 b1 a2 b2 a3 b3)| ≤ tick := by
  have h := floor_val (a:=a0*b0+a1*b1+a2*b2+a3*b3+B*(4*B+S)) (b:=B*(a0+b0+a1+b1+a2+b2+a3+b3)) ok
  have eq : ((((a0*b0+a1*b1+a2*b2+a3*b3+B*(4*B+S) : ℕ):ℝ) - ((B*(a0+b0+a1+b1+a2+b2+a3+b3) : ℕ):ℝ))/(S:ℝ)^2 - (B:ℝ)/S) =
      val a0*val b0 + val a1*val b1 + val a2*val b2 + val a3*val b3 := by
    simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hp := sr
    field_simp
    ring
  rw [eq] at h
  exact h

def madd (a0 b0 c : ℕ) :=
  (a0 ⊠ b0 ⊞ B ⊠ B ⊞ S ⊠ c ⊟ B ⊠ (a0 ⊞ b0)) ⊘ S

theorem madd_val {a0 b0 c : ℕ} (ok : 0 < madd a0 b0 c) :
    |val a0*val b0 + val c - val (madd a0 b0 c)| ≤ tick := by
  have h := floor_val (a:=a0*b0+B*B+S*c) (b:=B*(a0+b0)) ok
  have eq : ((((a0*b0+B*B+S*c : ℕ):ℝ) - ((B*(a0+b0) : ℕ):ℝ))/(S:ℝ)^2 - (B:ℝ)/S) =
      val a0*val b0 + val c := by
    simp only [val,Nat.cast_add,Nat.cast_mul]
    have hp := sr
    field_simp
    ring
  rw [eq] at h
  exact h

theorem error_ceil (n : ℕ) (k : ℕ) :
    (n:ℝ)/(S:ℝ)^2 + (k:ℝ) * tick ≤ raw (n/S + (k+1)) := by
  have he := le_of_abs_le (floor_raw n)
  rw [raw_add,show raw (k+1) = ((k:ℝ)+1)*tick by rw [raw,tick,Nat.cast_add,Nat.cast_one]; ring]
  linarith

theorem ceil_cube (n : ℕ) : raw n ^ 3 ≤ raw (n*n*n/(S*S)+1) := by
  have hp := sr
  have h : n*n*n < (n*n*n/(S*S)+1)*(S*S) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos S_pos S_pos)).mp (Nat.lt_succ_self _)
  have g : (n:ℝ)*n*n < (↑(n*n*n/(S*S)+1):ℝ)*((S:ℝ)*S) := by exact_mod_cast h
  rw [raw,raw]
  field_simp
  linarith only [g]

end Dyadic

end
end PackingM
