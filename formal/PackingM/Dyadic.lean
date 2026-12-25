module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section



namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
/-- Natural-number fixed point. Unsigned bounds use raw ticks, signed coefficients
are displaced by B. Positivity of each subtraction result is checked. -/
def S : ℕ := 309485009821345068724781056
def B : ℕ := 452312848583266388373324160190187140051835877600158453279131187530910662656

def raw (n : ℕ) := (n:ℝ) / S
def val (n : ℕ) := ((n:ℝ) - B) / S
def tick : ℝ := 1/(S:ℝ)

theorem S_pos : 0 < S := by decide +kernel
theorem B_pos : 0 < B := by decide +kernel
theorem sr : (0:ℝ) < S := Nat.cast_pos.mpr S_pos
theorem tick_pos : 0 < tick := one_div_pos.mpr sr
theorem raw_nonneg (n : ℕ) : 0 ≤ raw n := div_nonneg (by positivity) sr.le

theorem raw_add (a b : ℕ) : raw (a+b) = raw a + raw b := by
  rw [raw,Nat.cast_add,add_div]
  rfl

theorem raw_scale : raw S = 1 := div_self sr.ne'

theorem raw_mono {x y : ℕ} (h : x ≤ y) : raw x ≤ raw y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) sr.le

theorem val_zero : val B = 0 := by simp [val]

theorem val_offset (a : ℕ) : val (B+a) = raw a := by
  rw [val,Nat.cast_add,add_sub_cancel_left,raw]

def mag (a : ℕ) := (a ⊟ B) ⊞ (B ⊟ a)

theorem raw_mag (a : ℕ) : raw (mag a) = |val a| := by
  have h := sr
  change raw (a-B+(B-a)) = |val a|
  rw [raw,val,abs_div,abs_of_pos h]
  rcases le_total a B with h' | h'
  · rw [Nat.sub_eq_zero_of_le h',zero_add,Nat.cast_sub h',abs_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr h')),neg_sub]
  rw [Nat.sub_eq_zero_of_le h',add_zero,Nat.cast_sub h',abs_of_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr h'))]

theorem real_sub {a b : ℕ} (h : 0 < a-b) : ((a-b:ℕ):ℝ) = (a:ℝ) - (b:ℝ) :=
  Nat.cast_sub (by omega)

theorem real_div (a : ℕ) : (a:ℝ) = ↑(a/S) * (S:ℝ) + ↑(a%S) := by
  exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.div_add_mod a S).symm :
    a = a/S*S + a%S)

theorem floor_raw (a : ℕ) : |(a:ℝ)/(S:ℝ)^2 - raw (a/S)| ≤ tick := by
  have hp := sr
  have he : (a:ℝ)/(S:ℝ)^2 - raw (a/S) = (↑(a%S):ℝ)/S^2 := by
    unfold raw
    field_simp
    linarith only [real_div a]
  rw [he,abs_of_nonneg (by positivity),tick]
  have h : (↑(a%S):ℝ) < S := Nat.cast_lt.mpr (Nat.mod_lt _ S_pos)
  field_simp
  linarith

theorem floor_val {a b : ℕ} (h : 0 < (a-b)/S) :
    |(((a:ℝ)-b)/(S:ℝ)^2 - (B:ℝ)/S) - val ((a-b)/S)| ≤ tick := by
  have p : 0 < a-b := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.zero_div] at h; exact absurd h (by decide))
  rw [← real_sub p,val,sub_div,sub_sub_sub_cancel_right]
  exact floor_raw _

def plus (a b : ℕ) := a ⊞ b ⊟ B
def minus (a b : ℕ) := a ⊞ B ⊟ b

theorem plus_val {a b : ℕ} (h : 0 < plus a b) : val (plus a b) = val a + val b := by
  change 0 < a+b-B at h
  change val (a+b-B) = _
  rw [val,real_sub h,Nat.cast_add,val,val]
  ring

theorem minus_val {a b : ℕ} (h : 0 < minus a b) : val (minus a b) = val a - val b := by
  change 0 < a+B-b at h
  change val (a+B-b) = _
  rw [val,real_sub h,Nat.cast_add,val,val]
  ring

end Dyadic

end
end PackingM
