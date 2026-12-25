module

public import PackingM.Volume

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Filter MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ} [NeZero d]
local notation "E" => Space d

/-! Match the closed-ball convention for both the packed balls and
the growing observation windows. No periodicity or measurability hypothesis
on the center set is added. -/

def closedRegion (S : SpherePacking d) : Set E :=
  ⋃ x : S.centers, closedBall (x:E) (S.separation/2)

def closedDensity (S : SpherePacking d) : ℝ≥0∞ :=
  limsup (fun r : ℝ => volume (closedRegion S ∩ closedBall 0 r) /
    volume (closedBall (0:E) r)) atTop

theorem ball_agrees (x : E) (r : ℝ) :
    closedBall x r =ᵐ[volume] ball x r := by
  apply EventuallyEqSet.symm
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet (measure_closedBall_lt_top.ne)

theorem closed_agrees (S : SpherePacking d) :
    closedRegion S =ᵐ[volume] S.occupiedBallRegion := by
  have : Countable S.centers := countable_of_Lindelof_of_discrete (X:=S.centers)
  have h : ∀ᵐ y ∂volume, ∀ x : S.centers,
      y ∈ closedBall (x:E) (S.separation/2) ↔ y ∈ ball (x:E) (S.separation/2) :=
    ae_all_iff.mpr fun x => ball_agrees _ _
  filter_upwards [h] with y hy
  simp only [closedRegion,SpherePacking.occupiedBallRegion,Set.mem_iUnion]
  exact exists_congr hy

theorem closed_density_eq (S : SpherePacking d) :
    closedDensity S = S.upperPackingDensity := by
  have h (r : ℝ) : volume (closedRegion S ∩ closedBall 0 r) / volume (closedBall (0:E) r) =
      S.densityInsideRadius r := by
    unfold SpherePacking.densityInsideRadius
    rw [measure_congr ((closed_agrees S).inter (ball_agrees 0 r)),measure_congr (ball_agrees 0 r)]
  unfold closedDensity SpherePacking.upperPackingDensity
  rw [funext h]

theorem closed_constant :
    (⨆ S : SpherePacking d, closedDensity S) = SpherePackingConstant d := by
  simp only [closed_density_eq,SpherePackingConstant]

/-- Fully expanded interface for any set of centers and any positive
radius. Only the pairwise distance constraint is required. -/
theorem all_closed_packings {b : ℝ≥0∞} (hbound : SpherePackingConstant d < b) (A : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (hr : 0 < r) (hd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*r ≤ dist x y) :
    (limsup (fun L : ℝ =>
      volume ((⋃ x : A, closedBall (x : EuclideanSpace ℝ (Fin d)) r) ∩ closedBall 0 L) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) L)) atTop) <
        b := by
  let S : SpherePacking d :=
    { centers := A
      separation := 2*r
      separation_pos := by positivity
      centers_dist := fun ⦃x y⦄ h => hd x x.property y y.property
        (fun he => h (Subtype.ext he)) }
  rw [← closed_constant] at hbound
  have h := (le_iSup closedDensity S).trans_lt hbound
  simpa only [closedDensity,closedRegion,S,mul_div_cancel_left₀ r (by norm_num : (2:ℝ) ≠ 0)]
    using h

end
end PackingM
