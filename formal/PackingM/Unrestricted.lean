module

public import PackingM.PeriodicEnergy
public import PackingBase.Averaged

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)

open MeasureTheory
open scoped FourierTransform ENNReal SchwartzMap

/-- Reduction of the unrestricted density to a Fourier transform identity
for any certificate and matching test function. -/
theorem unrestricted {f : 𝓢((Space d), ℂ)}
    (hf : ∀ x, (f x).re = S.radial (‖x‖^2))
    (hr : ∀ x, ↑(𝓕 f x).re = 𝓕 f x)
    (hn : ∀ x, 0 ≤ (𝓕 f x).re)
    (hp : 0 < (𝓕 f 0).re) :
    SpherePackingConstant d ≤ S.cost.toNNReal / (𝓕 f 0).re.toNNReal *
      volume (Metric.ball (0 : (Space d)) (1 / 2)) := by
  have hd : 0 < (d:ℕ) := S.dim_pos
  rw [← periodic_packing_supremum_eq_unrestricted hd,
    periodic_packing_supremum_eq_unit_separation (d := d)]
  refine iSup_le fun P => iSup_le fun hP => ?_
  cases isEmpty_or_nonempty ↑P.centers with
  | inl _ => simp [P.packing_density_zero_of_empty_centers hd]
  | inr _ =>
    let b : Module.Basis (Fin d) ℤ P.lattice :=
      ((ZLattice.module_free ℝ P.lattice).chooseBasis).reindex
        (PeriodicSpherePacking.coordinateIndexEquiv P)
    have hB := ZSpan.fundamentalDomain_isBounded (Module.Basis.ofZLatticeBasis ℝ P.lattice b)
    have hD := PeriodicSpherePacking.basis_region_translates_cover_uniquely (S := P) b
    exact Averaged.density hr hn hp hP hB hD hd (Periodic.periodic_energy S hf hP hB hD hd)

end Certificate

end
end PackingM
