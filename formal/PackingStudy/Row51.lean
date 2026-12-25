module

public import PackingStudy.Comparison
public import PackingStudy.Earlier51
public import PackingM.Final51

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
namespace PackingStudy.Review.D51
noncomputable section
open scoped ENNReal

def candidate := (PackingM.N51.proof_of_interior PackingM.N51.interior_ok).cert.oddValue 25
def prior := Earlier51.originalValue
def adjusted := Earlier51.centeredValue

theorem fresh : Price 51 candidate 137005915248560678317370152879443843878 := by
  have h := PackingM.N51.interval_of_interior PackingM.N51.interior_ok
  exact ⟨h.valid,h.lower,h.upper⟩

theorem reference : Price 51 prior 137012081541418262802154527560750285407 := by
  have h := Earlier51.original_interval
  exact ⟨h.valid,h.lower,h.upper⟩

theorem tight : Price 51 adjusted 137012081445211842635690846711805600276 := by
  have h := Earlier51.centered_interval
  exact ⟨h.valid,h.lower,h.upper⟩

theorem original : Comparison 51 candidate prior
    137005915248560678317370152879443843879 137012081541418262802154527560750285407 137012081541418262802154527560750285407
    6166292857584484784374681306441528 6166292857584484784374681306441528 450054 := by
  apply certify fresh reference <;> norm_num [grid,percentage,dropPct]

theorem centered : Comparison 51 candidate adjusted
    137005915248560678317370152879443843879 137012081445211842635690846711805600276 137012081445211842635690846711805600276
    6166196651164318320693832361756397 6166196651164318320693832361756397 450047 := by
  apply certify fresh tight <;> norm_num [grid,percentage,dropPct]

theorem strict : SpherePackingConstant 51 < (137005915248560678317370152879443843879/10^45:ℝ≥0∞) :=
  PackingM.N51.bound

#print axioms original
#print axioms centered
#print axioms strict

end
end PackingStudy.Review.D51
