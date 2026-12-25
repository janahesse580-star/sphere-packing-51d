module

public import PackingBase.Monomial

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Harmonic

variable {d : ℕ}

def piece (j k : ℕ) (b : ℤ) : Vec d → Vec d → ℝ :=
  if 2*k ≤ j then fun x y => b * term k (j-2*k) x y else fun _ _ => 0

def series (j k : ℕ) : List ℤ → Vec d → Vec d → ℝ
  | [] => fun _ _ => 0
  | c::t => fun x y => piece j k c x y + series j (k+1) t x y

def keep (j k : ℕ) (a c : ℤ) : ℤ :=
  if 2*k ≤ j then c * (a-2*k)^2 else 0

def carry (d j k : ℕ) (a c : ℤ) : ℤ :=
  let m := j-2*k
  c * m * (4*k+(m:ℤ)-1+d-2*a)

/-- The two contributions with the same exponents are combined using
integer arithmetic. Zero entries after the last relevant index are allowed. -/
def step (d j k : ℕ) (a b : ℤ) : List ℤ → List ℤ
  | [] => [b]
  | c::t => (b+keep j k a c)::step d j (k+1) a (carry d j k a c) t

theorem piece_zero (j k : ℕ) :
    piece (d:=d) j k 0 = fun _ _ => 0 := by
  unfold piece
  split <;> simp

theorem piece_add (j k : ℕ) (a b : ℤ) :
    piece (d:=d) j k (a+b) = fun x y => piece j k a x y + piece j k b x y := by
  ext x y
  unfold piece
  split <;> simp [add_mul]

theorem piece_step (j k : ℕ) (a c : ℤ) (x y : Vec d) :
    raiseK a (piece j k c) x y = piece (j+1) k (keep j k a c) x y +
      piece (j+1) (k+1) (carry d j k a c) x y := by
  by_cases hk : 2*k ≤ j
  · have hk' : 2*k ≤ j+1 := by omega
    simp only [piece,ite_eq_left hk,ite_eq_left hk',raiseK_mul,raiseK_term,keep,carry]
    rw [show j+1-2*k = j-2*k+1 by omega]
    by_cases h : 2*(k+1) ≤ j+1
    · rw [ite_eq_left h, show j+1-2*(k+1) = j-2*k-1 by omega]
      push_cast
      ring
    · rw [ite_eq_right h,show j-2*k = 0 by omega]
      push_cast
      ring
  · rw [keep, ite_eq_right hk, piece_zero, show carry d j k a c = 0 by
      simp [carry,show j-2*k = 0 by omega],piece_zero]
    rw [piece,ite_eq_right hk,raiseK_zero,zero_add]

theorem series_step (j k : ℕ) (a b : ℤ) (cs : List ℤ) (x y : Vec d) :
    series (j+1) k (step d j k a b cs) x y =
      piece (j+1) k b x y + raiseK a (series j k cs) x y := by
  induction cs generalizing k b with
  | nil => simp only [step,series,raiseK_zero]
  | cons c t ih =>
    simp only [step,series,piece_add,ih,raiseK_add,piece_step]
    ring

theorem Gram.step {j : ℕ} {cs : List ℤ} (a : ℤ)
    (h : Gram (series (d:=d) j 0 cs)) :
    Gram (series (j+1) 0 (Harmonic.step d j 0 a 0 cs) (d:=d)) := by
  have eq : series (d:=d) (j+1) 0 (Harmonic.step d j 0 a 0 cs) =
      Harmonic.raiseK a (series j 0 cs) := by
    ext x y
    rw [series_step,piece_zero,zero_add]
  rw [eq]
  exact h.raiseK a

end Harmonic

end
end PackingBase
