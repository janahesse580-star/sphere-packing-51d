module

public import PackingM.Interior
public import PackingM.FullCube51
public import PackingM.Radial51

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
namespace PackingM.N51
noncomputable section

open PackingM.Dyadic

open scoped ENNReal
open PackingBase

theorem interior_ok : input.ang.Interior input.R := by
  have hr : input.R = 19/13 := by
    change 1 + ((6:ℕ):ℝ) / ((13:ℕ):ℝ) = 19/13
    norm_num
  rw [hr]
  apply PackingM.Dyadic.interior input.ang (p:=6) (h:=4)
  · change profile input.R 6 = _
    rw [hr]
  · change profile input.R 4 = _
    rw [hr]
  exact covered

theorem bound : SpherePackingConstant 51 < (137005915248560678317370152879443843879:ℝ≥0∞) / 10^45 :=
  conditional interior_ok

#check bound
#print axioms interior_ok
#print axioms bound

end
end PackingM.N51
