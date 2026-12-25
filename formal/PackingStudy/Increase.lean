module

public import PackingStudy.Archive

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

namespace Budget.Certificate

open Harmonic
open scoped Classical
variable {n : ℕ} (U : Budget.Certificate n)

/-- Increase only the double-origin entry of a kernel. This allows the
literal public charge and a smaller recentered charge to be certified
separately without conflating their prices. -/
def point (x : Space n) : ℝ := if x = 0 then 1 else 0

def raisedK (t : ℝ) (x y : Space n) := U.K x y + t*(point x * point y * 1)

theorem raised_left (t : ℝ) {x : Space n} (hx : x ≠ 0) (y : Space n) :
    U.raisedK t x y = U.K x y := by simp [raisedK,point,hx]

theorem raised_right (t : ℝ) (x : Space n) {y : Space n} (hy : y ≠ 0) :
    U.raisedK t x y = U.K x y := by simp [raisedK,point,hy]

theorem neZero {x : Space n} (hx : 1 ≤ ‖x‖) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hx)

def increase (t : ℝ) (ht : 0 ≤ t) : Budget.Certificate n where
  dim_pos := U.dim_pos
  K := U.raisedK t
  a := U.a
  A := U.A
  B := U.B
  weights := U.weights
  den := U.den
  a_ge := U.a_ge
  gram := U.gram.add (((Gram.one (E:=Space n)).weights id point).scale ht)
  K_triangle := by
    intro x y hx hy hz
    have h : 1 ≤ ‖y-x‖ := by rwa [norm_sub_rev]
    rw [U.raised_left _ (neZero hx),U.raised_left _ (neZero h),
      U.raised_left _ (neg_ne_zero.mpr (neZero hy))]
    exact U.K_triangle hx hy hz
  K_cutoff := by
    intro x hx y
    rw [U.raised_left _ (neZero (by linarith : 1 ≤ ‖x‖)),U.K_cutoff hx]
  allowance := U.allowance
  paid := U.paid
  correction := by
    intro I s z hz hp
    refine le_of_eq_of_le ?_ (U.correction s z hz hp)
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := neZero (hz i hi)
    rw [U.raised_left _ h,U.raised_left _ h,U.raised_right _ _ h]
  exterior := U.exterior
  charge_pos := by
    simpa [raisedK,point] using add_nonneg U.charge_pos ht
  freq_pos := U.freq_pos
  a_zero_pos := U.a_zero_pos
  b_zero_pos := U.b_zero_pos
  expandA := U.expandA
  expandB := U.expandB

theorem increased_origin (t : ℝ) (ht : 0 ≤ t) :
    (U.increase t ht).K 0 0 = U.K 0 0 + t := by simp [increase,raisedK,point]

end Budget.Certificate

namespace Legacy.Archive

def markedPrice (V : Archive) (s : PosRat) := ((V.P₀.add s).add V.E).div V.J
variable {n : ℕ} {V : Archive}

namespace Valid

variable (h : Valid n V)

def marked (s : PosRat) (hs : V.S.val ≤ s.val) :=
  h.cert.increase (s.val - V.S.val) (sub_nonneg.mpr hs)

theorem marked_charge (s : PosRat) (hs : V.S.val ≤ s.val) :
    (h.marked s hs).K 0 0 = s.val := by
  rw [marked,Budget.Certificate.increased_origin]
  change V.K h.positive 0 0 + _ = _
  rw [h.charge,add_sub_cancel]

theorem marked_ratio (s : PosRat) (hs : V.S.val ≤ s.val) :
    (h.marked s hs).ratio = (V.markedPrice s).val := by
  unfold Budget.Certificate.ratio Budget.Certificate.cost
  rw [h.marked_charge]
  change (V.A 0 + s.val + V.E.val)/V.B 0 = _
  rw [markedPrice,PosRat.value_div,PosRat.value_add,PosRat.value_add,h.a0,h.b0]

end Valid
end Legacy.Archive

end
end PackingStudy
