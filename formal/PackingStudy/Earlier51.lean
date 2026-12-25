module

public import PackingStudy.Prices
public import PackingStudy.Matrix51
public import PackingStudy.Allowance51
public import PackingStudy.Fourier51
public import PackingM.Outer51
public import PackingM.FullCube51
public import PackingM.Powers
public import PackingM.Interior

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

namespace PackingStudy.Earlier51
noncomputable section

open PackingM PackingBase Form Legacy
open scoped ENNReal

def data : Archive where
  source := 51
  ref := Shell51.approx
  rows := O51.kernel
  m := Fourier51.den
  a := Fourier51.ac
  b := Fourier51.bc
  w := Fourier51.weights
  P₀ := Fourier51.orig
  J := Fourier51.fourierOrigin
  S := ⟨304474162786992539145630643281818881106207260074464822671502681, 217377536256701580318645711261453774047491740500000000000000000, by decide +kernel⟩
  E := Shell51.budget

theorem hw : data.ang.W = profile (19/13) 6 := by
  change profile (1+(6:ℝ)/13) 6 = _
  rw [show (1:ℝ)+6/13=19/13 by norm_num]

theorem hu : data.ang.U = profile (19/13) 4 := by
  change profile (1+(6:ℝ)/13) 4 = _
  rw [show (1:ℝ)+6/13=19/13 by norm_num]

theorem sorted : data.ang.Ordered :=
  data.ang.powers_ordered (by norm_num : (1:ℝ)<19/13) (by decide) hw hu
    N51.outside (PackingM.Dyadic.interior data.ang hw hu N51.covered)

theorem price_eq : data.ref.g.val * data.rows.charge.val = data.S.val := by
  have h : Verified (2^8192) (data.ref.g.form.mul data.rows.charge.form)
      data.S.form = true := by decide +kernel
  simpa only [eval,Mixed.Value.ev,PosRat.ev] using identity h 0

theorem verified : Archive.Valid 51 data where
  positive := by decide
  allowed := by decide +kernel
  gain := O51.gain_pos
  matrix := O51.matrix_proof
  diagonal := fun _ => rfl
  zero := price_eq
  sorted := sorted
  off := by
    intro u hu
    change data.ang.W u = 0
    rw [hw]
    exact profile_zero (by decide) (by linarith)
  coverage := by
    change Annulus.Covered 51 Shell51.approx.a (Annulus.residual Shell51.approx)
      Shell51.approx.a Shell51.budget.val
    rw [Shell51.scale_eq]
    exact Shell51.allowance
  upper := Fourier51.upper
  sign := Fourier51.freq_pos
  a0 := Fourier51.origin
  b0 := Fourier51.origin_freq
  ca := Fourier51.aa
  cb := Fourier51.bb

def sourceCharge : PosRat := ⟨304474163004370075402332223600464592367661034121956563171502681, 217377536256701580318645711261453774047491740500000000000000000, by decide +kernel⟩

theorem le_source : data.S.val ≤ sourceCharge.val :=
  (PosRat.lt (by decide +kernel)).le

def original := verified.marked sourceCharge le_source
def centered := verified.marked data.S le_rfl

theorem price_source : original.ratio = (data.markedPrice sourceCharge).val :=
  verified.marked_ratio _ _

theorem price_centered : centered.ratio = data.price.val :=
  verified.marked_ratio _ _

def originalLo : PosRat := ⟨137012081541418262802154527560750285407, 10^45, by decide +kernel⟩
def originalHi : PosRat := ⟨137012081541418262802154527560750285408, 10^45, by decide +kernel⟩
def originalValue : ℝ := original.oddValue 25

theorem original_interval :
    Input.Checks.Encloses originalValue 51 originalLo originalHi :=
  verified.odd (k:=25) (by decide) sourceCharge le_source originalLo originalHi
    (by decide +kernel) (by decide +kernel)

theorem original_bound :
    SpherePackingConstant 51 < (137012081541418262802154527560750285408 / 10^45 : ℝ≥0∞) := by
  have h := original_interval.strict
  norm_num [originalHi,PosRat.enn] at h ⊢
  exact h

def centeredLo : PosRat := ⟨137012081445211842635690846711805600276, 10^45, by decide +kernel⟩
def centeredHi : PosRat := ⟨137012081445211842635690846711805600277, 10^45, by decide +kernel⟩
def centeredValue : ℝ := centered.oddValue 25

theorem centered_interval :
    Input.Checks.Encloses centeredValue 51 centeredLo centeredHi :=
  verified.odd (k:=25) (by decide) data.S le_rfl centeredLo centeredHi
    (by decide +kernel) (by decide +kernel)

theorem centered_bound :
    SpherePackingConstant 51 < (137012081445211842635690846711805600277 / 10^45 : ℝ≥0∞) := by
  have h := centered_interval.strict
  norm_num [centeredHi,PosRat.enn] at h ⊢
  exact h

#print axioms verified
#print axioms original_interval
#print axioms centered_interval
#print axioms original_bound
#print axioms centered_bound

end
end PackingStudy.Earlier51
