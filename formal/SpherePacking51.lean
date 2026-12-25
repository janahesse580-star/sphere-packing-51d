import SpherePacking51.Minimum
import SpherePacking51.Comparison
import PackingM.Closed

/-! Exact statements for dimension 51. No periodicity, regularity,
attainment or existence of a density limit is assumed. -/
namespace SpherePacking51
open Filter MeasureTheory Metric PackingStudy.Review
open scoped ENNReal
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem upper :
    SpherePackingConstant 51 < (137005915158352377127049796865432314639 : ℝ≥0∞) / 10^45 :=
  MPlus.D51.bound

theorem arbitrary (A : Set (EuclideanSpace ℝ (Fin 51))) (r : ℝ)
    (hr : 0 < r) (hd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*r ≤ dist x y) :
    limsup (fun L : ℝ =>
      volume ((⋃ x : A, closedBall (x : EuclideanSpace ℝ (Fin 51)) r) ∩ closedBall 0 L) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 51)) L)) atTop <
      (137005915158352377127049796865432314639 : ℝ≥0∞)/10^45 :=
  PackingM.all_closed_packings upper A r hr hd

theorem comparison :
    450061 / (10^8 : ℝ) < dropPct MPlus.D51.candidate D51.prior ∧
    dropPct MPlus.D51.candidate D51.prior < 450062 / (10^8 : ℝ) ∧
    450054 / (10^8 : ℝ) < dropPct MPlus.D51.candidate D51.adjusted ∧
    dropPct MPlus.D51.candidate D51.adjusted < 450055 / (10^8 : ℝ) := by
  have p := MPlus.Review.Row51.original
  have q := MPlus.Review.Row51.centered
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [percentage, Nat.cast_ofNat] using p.lower
  · simpa only [percentage, Nat.cast_ofNat] using (show dropPct MPlus.D51.candidate D51.prior < percentage 450062 from p.upper)
  · simpa only [percentage, Nat.cast_ofNat] using q.lower
  · simpa only [percentage, Nat.cast_ofNat] using (show dropPct MPlus.D51.candidate D51.adjusted < percentage 450055 from q.upper)

theorem saved :
    (6166286859465508641049846373285637 : ℝ) / 10^45 <
      D51.adjusted - MPlus.D51.candidate ∧ D51.adjusted < D51.prior := by
  constructor
  · simpa only [grid, Nat.cast_ofNat, Nat.cast_pow] using MPlus.Review.Row51.centered.separation
  have h : grid (137012081445211842635690846711805600276+1) < grid 137012081541418262802154527560750285407 := by
    norm_num [grid]
  exact D51.tight.upper.trans (h.trans D51.reference.lower)

#check upper
#check arbitrary
#check comparison
#check saved
#print axioms upper
#print axioms arbitrary
#print axioms comparison
#print axioms saved

end SpherePacking51
