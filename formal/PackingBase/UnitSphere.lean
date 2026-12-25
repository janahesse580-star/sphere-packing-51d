module

public import PackingBase.GramOps
public import PackingBase.Form

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Harmonic

open Form

def seriesForm (j k : ℕ) : List ℤ → Form
  | [] => Form.num 0
  | c::cs =>
    let h := if 2*k ≤ j then (Form.num c).mul (var.pow (j-2*k)) else Form.num 0
    h.add (seriesForm j (k+1) cs)

def blendForm (d j : ℕ) : List ℕ → Form
  | [] => Form.num 0
  | b::bs => ((Form.num b).mul (seriesForm j 0 (coeffs d j))).add (blendForm d (j+1) bs)

variable {d : ℕ} {x y : Vec d}

theorem seriesForm_correct (hx : rad x = 1) (hy : rad y = 1) (j k : ℕ) (cs : List ℤ) :
    eval (ip x y) (seriesForm j k cs) = series j k cs x y := by
  induction cs generalizing k with
  | nil => simp [seriesForm,series,eval]
  | cons c cs ih =>
    by_cases h : 2*k ≤ j <;>
      simp [seriesForm,series,piece,h,eval,term,hx,hy,ih]

theorem blendForm_correct (hx : rad x = 1) (hy : rad y = 1) (j : ℕ) (bs : List ℕ) :
    eval (ip x y) (blendForm d j bs) = blend d j bs x y := by
  induction bs generalizing j with
  | nil => simp [blendForm,blend,eval]
  | cons b bs ih => simp only [blendForm,blend,eval,Int.cast_natCast,seriesForm_correct hx hy,ih]

end Harmonic

end
end PackingBase
