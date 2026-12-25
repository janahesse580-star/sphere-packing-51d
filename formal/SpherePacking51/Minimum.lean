module

public import PackingStudy.Origin
public import PackingStudy.Matrix51
public import PackingM.Matrix51

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace PackingStudy.Origin
noncomputable section
open PackingBase PackingM Mixed

theorem fixedO51 : Fixed O51.kernel where
  d := by decide +kernel
  od := by decide +kernel
  ad := by decide +kernel
  bd := by decide +kernel
  cd := by decide +kernel
  oo := by unfold check; decide +kernel
  oa := by unfold check; decide +kernel
  ob := by unfold check; decide +kernel
  oc := by unfold check; decide +kernel
  rest := by decide +kernel

theorem minimumO51 (s : ℝ) :
    admissible O51.kernel O51.gain.val s ↔ O51.gain.val*O51.kernel.charge.val ≤ s :=
  sharp fixedO51 O51.gain_pos.le
    2173775362567015803186457112614537740474917405000000000000000 11017236311666861181890635477527482439464932058674218083415384854772870 5535785574019091765212251769169425599714625717360681646423244625331931 5454051275547632414731555715467174563974004680019041992511924359866498 (by decide +kernel) (by decide +kernel) s

#print axioms minimumO51

theorem fixedN51 : Fixed N51.kernel where
  d := by decide +kernel
  od := by decide +kernel
  ad := by decide +kernel
  bd := by decide +kernel
  cd := by decide +kernel
  oo := by unfold check; decide +kernel
  oa := by unfold check; decide +kernel
  ob := by unfold check; decide +kernel
  oc := by unfold check; decide +kernel
  rest := by decide +kernel

theorem minimumN51 (s : ℝ) :
    admissible N51.kernel N51.gain.val s ↔ N51.gain.val*N51.kernel.charge.val ≤ s :=
  sharp fixedN51 N51.gain_pos.le
    119557644941185869175255141193799575726120457275000000000000000 607042264129323472854977574659946587448423927172468073952327692281259130 304961868573889057373882261021166367662632849987934598969564823240806059 300481880859315735755045572802275128044301456657581800597227223703248782 (by decide +kernel) (by decide +kernel) s

#print axioms minimumN51

end
end PackingStudy.Origin
