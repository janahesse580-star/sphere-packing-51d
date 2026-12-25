module

public import PackingM.Energy
public import CohnElkies.SpherePacking.CohnElkiesBound

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)

open SpherePacking SpherePacking.CohnElkies Bornology
open scoped SchwartzMap

namespace Periodic

abbrev reps (P : PeriodicSpherePacking d) (D : Set (Space d)) := ↥(P.centers ∩ D)

def rep (P : PeriodicSpherePacking d) (D : Set (Space d)) (x : reps P D) : (Space d) := x.1

def shift (P : PeriodicSpherePacking d) : P.lattice →+ (Space d) :=
  P.lattice.subtype.toAddMonoidHom

variable {P : PeriodicSpherePacking d} {D : Set (Space d)}

theorem bounded_neighbors (x y : reps P D) :
    Set.Finite {u | ‖Orbit.edge (rep P D) (shift P) x (y,u)‖ < 2} := by
  let c : (Space d) := x.val - y.val
  have : DiscreteTopology (↥(P.lattice : Set (Space d))) := P.lattice_discrete
  have h : Set.Finite (Metric.closedBall c 2 ∩ (P.lattice : Set (Space d))) := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall ?_
    exact P.lattice.toAddSubgroup.isClosed_of_discreteTopology
  have h' := h.preimage (show Set.InjOn (fun u : P.lattice => (u:(Space d))) _ from
    Subtype.val_injective.injOn)
  apply h'.subset
  intro u hu
  change ‖y.val - x.val + (u:(Space d))‖ < 2 at hu
  refine ⟨?_,u.property⟩
  change (u:(Space d)) ∈ Metric.closedBall (x.val - y.val) 2
  rw [Metric.mem_closedBall,dist_eq_norm,show (u:(Space d))-(x.val-y.val)=y.val-x.val+(u:(Space d)) by abel]
  exact hu.le

theorem separated (hP : P.separation = 1)
    (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) :
    Orbit.Separated (rep P D) (shift P) := by
  rintro x ⟨y,u⟩ h
  have hn : (u:(Space d))+y.val ≠ x.val := by
    intro he
    have hu : u = 0 := (hD y.val).unique
      (show (u:(Space d))+y.val ∈ D from he ▸ x.property.2) (by simpa using y.property.2)
    have hy : y = x := Subtype.ext (by simpa [hu] using he)
    exact h (Prod.ext hy hu)
  have hd : 1 ≤ dist ((u:(Space d))+y.val) x.val := by
    rw [← hP]
    exact P.toSpherePacking.distinct_centers_separation_bound _ _
      (P.lattice_action u.property y.property.1) x.property.1 hn
  change 1 ≤ ‖y.val-x.val+(u:(Space d))‖
  rw [dist_eq_norm,show (u:(Space d))+y.val-x.val=y.val-x.val+(u:(Space d)) by abel] at hd
  exact hd

theorem periodic_energy {f : 𝓢((Space d), ℂ)}
    (hf : ∀ x, (f x).re = S.radial (‖x‖^2)) (hP : P.separation = 1)
    (hB : IsBounded D) (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) (hd : 0 < (d:ℕ)) :
    ∑' (x : reps P D) (y : reps P D) (u : P.lattice),
      (f (x.val-y.val+(u:(Space d)))).re ≤ ↑(P.boundedCenterRepresentativeCount hd hB) * S.cost := by
  let : Fintype (reps P D) := P.instFintypeBoundedCenterRepresentatives hd hB
  have hs (i j : reps P D) :
      Summable (fun u => S.radial (‖Orbit.edge (rep P D) (shift P) i (j,u)‖^2)) := by
    have h := summable_lattice_shift_real_parts P.lattice f (j.val-i.val)
    simp only [hf] at h
    exact h
  have H := Orbit.total_energy S (separated hP hD) (bounded_neighbors (P:=P) (D:=D)) hs
  simp only [tsum_fintype,hf,PeriodicSpherePacking.boundedCenterRepresentativeCount]
  exact H

end Periodic

end Certificate

end
end PackingM
