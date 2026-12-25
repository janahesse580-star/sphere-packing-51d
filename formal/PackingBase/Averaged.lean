module

public import CohnElkies.SpherePacking.CohnElkiesBound

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

/- Adapted from CohnElkies/SpherePacking/CohnElkiesBound.lean.
Copyright 2026 Seewoo Lee. Apache License 2.0. See NOTICE-CohnElkies
and LICENSE-CohnElkies. Changes: expose the averaged Poisson identity,
replace the pointwise geometric estimate by a summed hypothesis, and
keep an independent positive zero-frequency normalization. -/

namespace Averaged
open scoped Real
open Complex (I)
open SpherePacking SpherePacking.CohnElkies MeasureTheory Complex Real Bornology Module
open scoped FourierTransform ENNReal SchwartzMap BigOperators

variable {d : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
variable {P : PeriodicSpherePacking d} {D : Set (EuclideanSpace ℝ (Fin d))}

theorem poisson
    (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), ↑(𝓕 f x).re = (𝓕 f x))
    (hD_isBounded : IsBounded D) (hd : 0 < d) :
    (∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice),
        (f (↑x - ↑y + ↑ℓ)).re) = (1 / ZLattice.covolume P.lattice volume) *
      ∑' m : SchwartzMap.polarIntegerLattice (d := d) P.lattice, (𝓕 ⇑f m).re *
        ‖∑' x : ↑(P.centers ∩ D), exp (2 * π * I * ⟪(x : EuclideanSpace ℝ (Fin d)), (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])‖ ^ 2 := by
  classical
  let : Fintype ↑(P.centers ∩ D) := P.instFintypeBoundedCenterRepresentatives hd hD_isBounded
  let E := EuclideanSpace ℝ (Fin d)
  have hcharacter (x y : ↑(P.centers ∩ D))
      (m : SchwartzMap.polarIntegerLattice (d := d) P.lattice) :
      exp (2 * π * I * ⟪(x : E) - (y : E), (m : E)⟫_[ℝ]) =
        exp (2 * π * I * ⟪(x : E), (m : E)⟫_[ℝ]) *
          (starRingEnd ℂ) (exp (2 * π * I * ⟪(y : E), (m : E)⟫_[ℝ])) := by
    have hinner : ⟪(x : E) - (y : E), (m : E)⟫_[ℝ] =
        ⟪(x : E), (m : E)⟫_[ℝ] - ⟪(y : E), (m : E)⟫_[ℝ] := by
      simpa only [← RCLike.inner_eq_wInner_one] using
        inner_sub_left (x : E) (y : E) (m : E)
    rw [hinner, Complex.ofReal_sub, show (2 * (π : ℂ) * I * ((⟪(x : E), (m : E)⟫_[ℝ] : ℂ) -
          ⟪(y : E), (m : E)⟫_[ℝ])) =
        2 * (π : ℂ) * I * (⟪(x : E), (m : E)⟫_[ℝ] : ℂ) +
          -(2 * (π : ℂ) * I * (⟪(y : E), (m : E)⟫_[ℝ] : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg_two_pi_mul_I]
  have hfactor (m : SchwartzMap.polarIntegerLattice (d := d) P.lattice) :
      (∑' x : ↑(P.centers ∩ D), ∑' y : ↑(P.centers ∩ D),
          exp (2 * π * I * ⟪(x : E) - (y : E), (m : E)⟫_[ℝ])) =
        (‖∑' x : ↑(P.centers ∩ D), exp (2 * π * I * ⟪(x : E), (m : E)⟫_[ℝ])‖ ^ 2 : ℝ) := by
    simp_rw [tsum_fintype, hcharacter]
    calc
      _ = (∑ x : ↑(P.centers ∩ D), exp (2 * π * I * ⟪(x : E), (m : E)⟫_[ℝ])) *
            ∑ y : ↑(P.centers ∩ D), (starRingEnd ℂ)
              (exp (2 * π * I * ⟪(y : E), (m : E)⟫_[ℝ])) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
      _ = (∑ x : ↑(P.centers ∩ D), exp (2 * π * I * ⟪(x : E), (m : E)⟫_[ℝ])) *
            (starRingEnd ℂ) (∑ y : ↑(P.centers ∩ D),
              exp (2 * π * I * ⟪(y : E), (m : E)⟫_[ℝ])) := by rw [map_sum]
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hSpectral : Summable fun m : SchwartzMap.polarIntegerLattice (d := d) P.lattice ↦
      ((𝓕 f m).re : ℂ) *
        (‖∑' x : ↑(P.centers ∩ D), exp (2 * π * I * ⟪(x : E), (m : E)⟫_[ℝ])‖ ^ 2 : ℝ) := by
    have hFull : Summable fun m : SchwartzMap.polarIntegerLattice (d := d) P.lattice ↦
        ∑ x : ↑(P.centers ∩ D), ∑ y : ↑(P.centers ∩ D), 𝓕 f (m : E) *
          exp (2 * π * I * ⟪(x : E) - (y : E), (m : E)⟫_[ℝ]) :=
      summable_sum fun x _ ↦ summable_sum fun y _ ↦
        summable_fourier_character f P ((x : E) - (y : E))
    refine (summable_congr fun m ↦ ?_).mp hFull
    rw [← hRealFourier (m : E), ← hfactor m]
    simp [tsum_fintype, Finset.mul_sum]
  rw [packing_bound_complete_estimate_refined hD_isBounded hd]
  simp_rw [SchwartzMap.latticePoissonSummationFormula P.lattice f, ← SchwartzMap.fourier_coe]
  rw [packing_spectral_sum_exchange f hRealFourier P hD_isBounded hd]
  simp_rw [hfactor]
  rw [one_div (ZLattice.covolume P.lattice volume : ℂ), ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_tsum hSpectral, ← one_div]
  congr 1
  refine tsum_congr fun m ↦ ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]


theorem density [Nonempty P.centers] {M : ℝ}
    (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), ↑(𝓕 f x).re = (𝓕 f x))
    (hCohnElkies₂ : ∀ x : EuclideanSpace ℝ (Fin d), (𝓕 f x).re ≥ 0)
    (hfourier : 0 < (𝓕 f 0).re) (hP : P.separation = 1)
    (hD_isBounded : IsBounded D) (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hd : 0 < d)
    (hEnergy : (∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice),
        (f (↑x - ↑y + ↑ℓ)).re) ≤ ↑(P.boundedCenterRepresentativeCount hd hD_isBounded) * M) :
    P.upperPackingDensity ≤ M.toNNReal / (𝓕 f 0).re.toNNReal *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hcount : 0 < (P.boundedCenterRepresentativeCount hd hD_isBounded : ℝ) := by
    rw [← P.orbit_cardinality_eq_bounded_representatives hd hD_isBounded hD_unique_covers]
    have hpos : 0 < P.centerOrbitCardinality := by
      unfold PeriodicSpherePacking.centerOrbitCardinality
      exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (Classical.choice inferInstance)⟩
    exact_mod_cast hpos
  have hcovolume : 0 < ZLattice.covolume P.lattice volume := by
    rw [SchwartzMap.lattice_covolume_eq_coordinate_determinant]
    refine abs_pos.mpr fun hdet ↦ ?_
    have hdetcomp := congrArg (LinearMap.det : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)) →* ℝ)
      (show (SchwartzMap.latticeCoordinateEquiv P.lattice).toLinearMap *
        (SchwartzMap.latticeCoordinateEquiv P.lattice).symm.toLinearMap = 1 by ext x; simp)
    simp [map_mul, hdet] at hdetcomp
  rw [poisson hRealFourier hD_isBounded hd] at hEnergy
  have hestimate := (packing_bound_spectral_estimate hCohnElkies₂ hD_isBounded hd).trans hEnergy
  have hcancel : (P.boundedCenterRepresentativeCount hd hD_isBounded : ℝ) * (𝓕 f 0).re ≤
      M * ZLattice.covolume P.lattice volume := by
    refine le_of_mul_le_mul_left ?_ hcount
    have hscaled : (P.boundedCenterRepresentativeCount hd hD_isBounded : ℝ) ^ 2 * (𝓕 f 0).re ≤
        ((P.boundedCenterRepresentativeCount hd hD_isBounded : ℝ) * M) *
          ZLattice.covolume P.lattice volume := (div_le_iff₀ hcovolume).mp hestimate
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hnonnegative := ENNReal.ofReal_le_ofReal
    ((div_le_div_iff₀ hcovolume hfourier).mpr hcancel)
  rw [ENNReal.ofReal_div_of_pos hcovolume, ENNReal.ofReal_div_of_pos hfourier] at hnonnegative
  have hnonnegative' : (P.boundedCenterRepresentativeCount hd hD_isBounded : ℝ≥0∞) /
      (ZLattice.covolume P.lattice volume).toNNReal ≤
        M.toNNReal / (𝓕 f 0).re.toNNReal := by
    simpa [ENNReal.ofReal] using hnonnegative
  rw [P.density_eq_numReps_mul_volume_ball_div_covolume hd, hP,
    P.orbit_cardinality_eq_bounded_representatives hd hD_isBounded hD_unique_covers]
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_left hnonnegative'
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))

end Averaged

end
end PackingBase
