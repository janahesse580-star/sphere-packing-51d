module

public import PackingStudy.Increase

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

namespace Legacy

open PackingM.PosRat PackingM.Certificate
open scoped ENNReal

def evenQ (T : PosRat) (a k : ℕ) (h : 0 < a) :=
  (T.mul (((PosRat.of a h).div Input.four).pow k)).div (PosRat.of k.factorial (Nat.factorial_pos k))

def oddQ (T : PosRat) (a d k : ℕ) (h : 0 < a) :=
  ((T.pow 2).mul ((PosRat.of a h).pow d)).div
    ((Input.four.pow k).mul ((PosRat.of d.doubleFactorial (Nat.doubleFactorial_pos d)).pow 2))

theorem even_val (T : PosRat) (a k : ℕ) (h : 0 < a) :
    (evenQ T a k h).val = evenValue T.val a k := by
  simp only [evenQ,evenValue,Input.four,value_div,value_mul,value_pow,value_of,Nat.cast_ofNat]

theorem odd_val (T : PosRat) (a d k : ℕ) (h : 0 < a) :
    (oddQ T a d k h).val = oddScaled T.val a d k := by
  simp only [oddQ,oddScaled,Input.four,value_div,value_mul,value_pow,value_of,Nat.cast_ofNat]

namespace Archive.Valid
variable {n : ℕ} {V : Archive} (h : Valid n V)

theorem even {k : ℕ} (hd : n = 2*k) (s : PosRat) (hs : V.S.val ≤ s.val)
    (lo hi : PosRat)
    (ha : lo.below (evenQ (V.markedPrice s) V.ref.a k V.ref.a_pos))
    (hb : (evenQ (V.markedPrice s) V.ref.a k V.ref.a_pos).below hi) :
    Input.Checks.Encloses (evenValue (h.marked s hs).ratio (h.marked s hs).a k) n lo hi := by
  have h1 := PosRat.lt ha
  have h2 := PosRat.lt hb
  rw [even_val,← h.marked_ratio s hs] at h1 h2
  exact ⟨h1,h2,(h.marked s hs).even_bound hd⟩

theorem odd {k : ℕ} (hd : n = 2*k+1) (s : PosRat) (hs : V.S.val ≤ s.val)
    (lo hi : PosRat)
    (ha : ((lo.pow 2).mul upperPi).below (oddQ (V.markedPrice s) V.ref.a n k V.ref.a_pos))
    (hb : (oddQ (V.markedPrice s) V.ref.a n k V.ref.a_pos).below ((hi.pow 2).mul lowerPi)) :
    Input.Checks.Encloses ((h.marked s hs).oddValue k) n lo hi := by
  have h1 := PosRat.lt ha
  have h2 := PosRat.lt hb
  rw [odd_val,← h.marked_ratio s hs,value_mul,value_pow,upperPi_val] at h1
  rw [odd_val,← h.marked_ratio s hs,value_mul,value_pow,lowerPi_val] at h2
  exact ⟨(h.marked s hs).odd_lower hd lo.pos h1,(h.marked s hs).odd_upper hd hi.pos h2,
    (h.marked s hs).odd_bound hd⟩

end Archive.Valid
end Legacy

end
end PackingStudy
