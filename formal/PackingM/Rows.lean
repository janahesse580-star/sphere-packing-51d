module

public import PackingM.Certificate
public import PackingBase.Squares

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Harmonic Form

namespace Mixed

/-- The first coefficient is the origin feature. The remaining coefficients
act on W, W·u and W·u² at a nonzero point. -/
structure Row where
  m : ℕ
  o : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

abbrev Rows := List Row
abbrev Blocks := List Rows
abbrev F := Row → ℝ

def innerB (x y : F) : Rows → ℝ
  | [] => 0
  | r::rs => (r.m:ℝ) * (x r * y r) + innerB x y rs

def scalar (d j : ℕ) (t : ℝ) := eval t (seriesForm j 0 (coeffs d j))

def mix (d : ℕ) (t : ℝ) (x y : F) (j : ℕ) : Blocks → ℝ
  | [] => 0
  | r::rs => innerB x y r * scalar d j t + mix d t x y (j+1) rs

theorem one_block {I : Type} {d : ℕ} (j : ℕ) (z : I → Vec d) (v : I → F)
    (hs : ∀ i, rad (z i) = 1) (r : Rows) :
    Gram (fun x y => innerB (v x) (v y) r * scalar d j (ip (z x) (z y))) := by
  induction r with
  | nil => simp only [innerB,zero_mul]; exact Gram.zero
  | cons a r ih =>
    have h := ((Gram.zonal d j).weights z (fun x => v x a)).scale
      (Nat.cast_nonneg (α:=ℝ) a.m)
    have g := h.add ih
    simp only [innerB,add_mul,mul_assoc,scalar,seriesForm_correct (hs _) (hs _)] at g ⊢
    exact g

theorem gram {I : Type} {d : ℕ} (j : ℕ) (z : I → Vec d) (v : I → F)
    (hs : ∀ i, rad (z i) = 1) (R : Blocks) :
    Gram (fun x y => mix d (ip (z x) (z y)) (v x) (v y) j R) := by
  induction R generalizing j with
  | nil => simp only [mix]; exact Gram.zero
  | cons a r ih => exact (one_block j z v hs a).add (ih (j+1))

def integ (p q : Row → ℤ) : Rows → ℤ
  | [] => 0
  | r::rs => (r.m:ℤ) * (p r * q r) + integ p q rs

def tableF (d : ℕ) (p q : Row → ℤ) (j : ℕ) : Blocks → Form
  | [] => Form.num 0
  | r::rs => ((Form.num (integ p q r)).mul (seriesForm j 0 (coeffs d j))).add
      (tableF d p q (j+1) rs)

def lift (p : Row → ℤ) : F := fun r => p r

theorem integ_ev (p q : Row → ℤ) (r : Rows) :
    (integ p q r:ℝ) = innerB (lift p) (lift q) r := by
  induction r with
  | nil => simp [integ,innerB]
  | cons a r ih =>
    rw [integ,innerB,Int.cast_add,ih,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
    rfl

theorem table_ev (d : ℕ) (t : ℝ) (p q : Row → ℤ) (j : ℕ) (R : Blocks) :
    eval t (tableF d p q j R) = mix d t (lift p) (lift q) j R := by
  induction R generalizing j with
  | nil => simp [tableF,eval,mix]
  | cons r R ih =>
    rw [mix,tableF,eval,eval,eval,ih,integ_ev]
    rfl

end Mixed

end
end PackingM
