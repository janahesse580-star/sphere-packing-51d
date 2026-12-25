module

public import MPlus.D51
public import PackingStudy.Row51

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

namespace MPlus.Review
noncomputable section
open scoped ENNReal
open PackingStudy.Review

namespace Row51
theorem price : Price 51 MPlus.D51.candidate 137005915158352377127049796865432314638 := by
  have a := MPlus.D51.interval
  exact ⟨a.valid,a.lower,a.upper⟩

theorem original : Comparison 51 MPlus.D51.candidate PackingStudy.Review.D51.prior
    137005915158352377127049796865432314639 137012081541418262802154527560750285407 137012081541418262802154527560750285407
    6166383065885675104730695317970768 6166383065885675104730695317970768 450061 := by
  apply certify price PackingStudy.Review.D51.reference <;> norm_num [grid,percentage,dropPct]

theorem centered : Comparison 51 MPlus.D51.candidate PackingStudy.Review.D51.adjusted
    137005915158352377127049796865432314639 137012081445211842635690846711805600276 137012081445211842635690846711805600276
    6166286859465508641049846373285637 6166286859465508641049846373285637 450054 := by
  apply certify price PackingStudy.Review.D51.tight <;> norm_num [grid,percentage,dropPct]

#print axioms original
#print axioms centered
end Row51

end
end MPlus.Review
