module

public import PackingM.Endpoints

@[expose] public section
set_option autoImplicit false

namespace PackingStudy.Budget
noncomputable section

open PackingBase PackingM

section

open Harmonic

/-- Corrected pair terms are bounded in aggregate around any one
center. The exterior sign is imposed only beyond radius four. -/
structure Certificate (d : ℕ) where
  dim_pos : 0 < d
  K : Space d → Space d → ℝ
  a : ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  weights : List ℤ
  den : ℕ
  a_ge : 1 ≤ a
  gram : Gram K
  K_triangle : ∀ {u v : Space d}, 1 ≤ ‖u‖ → 1 ≤ ‖v‖ → 1 ≤ ‖u-v‖ →
    K u v + K (v-u) (-u) + K (-v) (u-v) ≤ 0
  K_cutoff : ∀ {x : Space d}, 2 ≤ ‖x‖ → ∀ y, K x y = 0
  allowance : ℝ
  paid : 0 ≤ allowance
  correction : ∀ {I : Type} (s : Finset I) (z : I → Space d),
    (∀ i ∈ s, 1 ≤ ‖z i‖) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ ‖z i - z j‖) →
      ∑ i ∈ s, (Real.exp (-(a*‖z i‖^2)) * A (a*‖z i‖^2) +
        (K (z i) (z i) + K (z i) 0 + K 0 (z i))) ≤ allowance
  exterior : ∀ u : Space d, 4 ≤ ‖u‖ → Real.exp (-(a*‖u‖^2)) * A (a*‖u‖^2) ≤ 0
  charge_pos : 0 ≤ K 0 0
  freq_pos : ∀ x, 0 ≤ x → 0 ≤ B x
  a_zero_pos : 0 < A 0
  b_zero_pos : 0 < B 0
  expandA : ∀ x, A x = horner x (chain 0 2 weights) / den
  expandB : ∀ x, B x = horner x (chain d (-2) weights) / den

namespace Certificate
variable {d : ℕ} (S : Certificate d)

def radial (s : ℝ) := Real.exp (-(S.a*s)) * S.A (S.a*s)

def cost : ℝ := S.A 0 + S.K 0 0 + S.allowance

theorem cost_pos : 0 < S.cost :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg S.a_zero_pos S.charge_pos) S.paid

theorem a_pos : 0 < S.a := lt_of_lt_of_le zero_lt_one S.a_ge

theorem K_nonnegative {ι : Type} (s : Finset ι) (z : ι → Space d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, S.K (z i) (z j) := S.gram.nonnegative s z

theorem K_symm (x y : Space d) : S.K x y = S.K y x := by
  obtain ⟨I,inst,F,hF⟩ := S.gram
  rw [hF,hF]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem origin_cost : S.radial (‖(0:Space d)‖^2) + S.K 0 0 + S.allowance = S.cost := by
  simp [radial,cost]

end Certificate

end

section

namespace Certificate
variable {d : ℕ} (S : Certificate d)
local notation "E" => Space d

open scoped Classical

/-- Terms with three distinct centers. Repetitions are handled separately. -/
def strictK (u v : E) : ℝ :=
  if u = 0 ∨ v = 0 ∨ u = v then 0 else S.K u v

theorem strict_triple {u v : E}
    (hu : u ≠ 0 → 1 ≤ ‖u‖) (hv : v ≠ 0 → 1 ≤ ‖v‖)
    (hd : u ≠ v → 1 ≤ ‖u-v‖) :
    S.strictK u v + S.strictK (v-u) (-u) + S.strictK (-v) (u-v) ≤ 0 := by
  by_cases hx : u = 0
  · simp [strictK,hx]
  by_cases hy : v = 0
  · simp [strictK,hy]
  by_cases he : u = v
  · simp [strictK,he]
  have hn : v-u ≠ -u := by
    intro h
    apply hy
    rw [← sub_add_cancel v u, h, neg_add_cancel]
  have hm : -v ≠ u-v := by
    intro h
    apply hx
    rw [← sub_add_cancel u v, ← h, neg_add_cancel]
  unfold strictK
  rw [ite_eq_right (not_or_intro hx (not_or_intro hy he)),
    ite_eq_right (not_or_intro (sub_ne_zero.mpr (Ne.symm he)) (not_or_intro (neg_ne_zero.mpr hx) hn)),
    ite_eq_right (not_or_intro (neg_ne_zero.mpr hy) (not_or_intro (sub_ne_zero.mpr he) hm))]
  exact S.K_triangle (hu hx) (hv hy) (hd he)

theorem strict_cutoff {u v : E} (h : 2 ≤ ‖u‖ ∨ 2 ≤ ‖v‖) : S.strictK u v = 0 := by
  unfold strictK
  split
  · rfl
  rcases h with hu | hv
  · exact S.K_cutoff hu v
  · rw [S.K_symm,S.K_cutoff hv]

variable {A : Type} [DecidableEq A]

theorem sum_row (s : Finset A) (o : A) (ho : o ∈ s) (z : A → E) (hz : z o = 0)
    (hinj : Function.Injective z) (i : A) (hi : i ∈ s.erase o) :
    ∑ j ∈ s, S.K (z i) (z j) =
      (∑ j ∈ s, S.strictK (z i) (z j)) + S.K (z i) (z i) + S.K (z i) 0 := by
  have hi0 : z i ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (hinj (h.trans hz.symm))
  rw [← Finset.sum_erase_add _ _ ho, ← Finset.sum_erase_add _ _ ho]
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi]
  have h : ∑ j ∈ (s.erase o).erase i, S.K (z i) (z j) =
      ∑ j ∈ (s.erase o).erase i, S.strictK (z i) (z j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hji,hjo⟩ := Finset.mem_erase.mp hj
    have hj0 : z j ≠ 0 := fun he => (Finset.mem_erase.mp hjo).1 (hinj (he.trans hz.symm))
    simp [strictK,hi0,hj0,hinj.ne hji.symm]
  rw [h,hz,show S.strictK (z i) (z i) = 0 by simp [strictK],
    show S.strictK (z i) 0 = 0 by simp [strictK],add_zero,add_zero]

/-- Local finite energy bound. The origin contributes only K(0,0).
Every other diagonal contributes three terms, not three copies of one term. -/
theorem local_energy (s : Finset A) (o : A) (ho : o ∈ s) (z : A → E) (hz : z o = 0)
    (hinj : Function.Injective z) (hs : ∀ i, i ≠ o → 1 ≤ ‖z i‖)
    (hd : ∀ i j, i ≠ j → 1 ≤ ‖z i - z j‖) :
    ∑ i ∈ s, S.radial (‖z i‖^2) ≤
      S.cost + ∑ i ∈ s, ∑ j ∈ s, S.strictK (z i) (z j) := by
  let f := fun i => S.radial (‖z i‖^2)
  let e := fun i => ∑ j ∈ s, S.K (z i) (z j)
  let r := fun i => ∑ j ∈ s, S.strictK (z i) (z j)
  let b := fun i => S.K 0 (z i)
  let q := fun i => f i + (S.K (z i) (z i) + S.K (z i) 0 + S.K 0 (z i))
  have hq : ∑ i ∈ s.erase o, q i ≤ S.allowance :=
    S.correction _ _ (fun i hi => hs i (Finset.mem_erase.mp hi).1)
      (fun i _ j _ => hd i j)
  have hsum : ∑ i ∈ s.erase o, (f i + e i + b i) =
      ∑ i ∈ s.erase o, (r i + q i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hh : e i = r i + S.K (z i) (z i) + S.K (z i) 0 := S.sum_row s o ho z hz hinj i hi
    dsimp only [q,b]
    rw [hh]
    ring
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have ho1 : f o + b o + S.allowance = S.cost := by simp only [f,b,hz,S.origin_cost]
  have ho2 : e o = ∑ i ∈ s, b i := by simp only [e,b,hz]
  have ho3 : r o = 0 := by simp [r,hz,strictK]
  have hpsd : 0 ≤ ∑ i ∈ s, e i := S.K_nonnegative s z
  change ∑ i ∈ s, f i ≤ S.cost + ∑ i ∈ s, r i
  linarith only [hsum,hq,hpsd,ho1,ho2,ho3,Finset.sum_erase_add s f ho,
    Finset.sum_erase_add s b ho,Finset.sum_erase_add s e ho,Finset.sum_erase_add s r ho]

end Certificate

end

section

namespace Certificate
variable {d : ℕ} (S : Certificate d)

/-! Anchors are period representatives. A neighbor is a representative
together with a lattice translation. The orbit argument works for any
additive translation group. -/
namespace Orbit

variable {I L : Type} [AddCommGroup L]
open PackingM.Certificate.Orbit
variable {X : I → (Space d)} {τ : L →+ (Space d)}

def orbitTerm (X : I → (Space d)) (τ : L →+ (Space d)) (w : Triple I L) :=
  S.strictK (edge X τ w.1 w.2.1) (edge X τ w.1 w.2.2)

theorem rot_sum (h : Separated X τ) (w : Triple I L) :
    orbitTerm S X τ w + orbitTerm S X τ (rot w) + orbitTerm S X τ (rot.symm w) ≤ 0 := by
  rcases w with ⟨i,⟨j,u⟩,⟨k,v⟩⟩
  have he : edge X τ j (i,-u) = -edge X τ i (j,u) := by
    simp only [edge,map_neg]; abel
  have hf : edge X τ k (i,-v) = -edge X τ i (k,v) := by
    simp only [edge,map_neg]; abel
  have hu : edge X τ i (j,u) ≠ 0 → 1 ≤ ‖edge X τ i (j,u)‖ := by
    intro h0
    exact h i _ (fun heq => h0 (by rw [heq,edge_self]))
  have hv : edge X τ i (k,v) ≠ 0 → 1 ≤ ‖edge X τ i (k,v)‖ := by
    intro h0
    exact h i _ (fun heq => h0 (by rw [heq,edge_self]))
  have hh := S.strict_triple hu hv (fun hn => h.dist i _ _ (fun heq => hn (congrArg _ heq)))
  rw [edge_sub,edge_sub,← he,← hf] at hh
  exact hh

end Orbit

end Certificate

end

section

namespace Certificate
variable {d : ℕ} (S : Certificate d)

namespace Orbit

open PackingM.Certificate.Orbit
variable {I L : Type} [Fintype I] [AddCommGroup L]
variable {X : I → (Space d)} {τ : L →+ (Space d)}

theorem orbit_nonpos (h : Separated X τ) (s : Finset (I × L))
    (hs : ∀ i p, p ∉ s → 2 ≤ ‖edge X τ i p‖) :
    ∑ i, ∑ p ∈ s, ∑ q ∈ s, S.strictK (edge X τ i p) (edge X τ i q) ≤ 0 := by
  classical
  have h0 : ∀ w, w ∉ (Finset.univ : Finset I) ×ˢ (s ×ˢ s) → orbitTerm S X τ w = 0 := by
    rintro ⟨i,p,q⟩ hw
    simp only [Finset.mem_product,Finset.mem_univ,true_and] at hw
    apply S.strict_cutoff
    by_cases hp : p ∈ s
    · exact Or.inr (hs i q (fun hq => hw ⟨hp,hq⟩))
    · exact Or.inl (hs i p hp)
  have hh := reindex_three rot (orbitTerm S X τ) _ h0 (rot_sum S h)
  simpa only [Finset.sum_product,orbitTerm] using hh

theorem finite_energy (h : Separated X τ) (s : Finset (I × L))
    (hs : ∀ i p, p ∉ s → 2 ≤ ‖edge X τ i p‖) :
    ∑ i, ∑ p ∈ s, S.radial (‖edge X τ i p‖^2) ≤ Fintype.card I * S.cost := by
  classical
  have hloc (i : I) : ∑ p ∈ s, S.radial (‖edge X τ i p‖^2) ≤
      S.cost + ∑ p ∈ s, ∑ q ∈ s, S.strictK (edge X τ i p) (edge X τ i q) := by
    have ho : (i,0) ∈ s := by
      by_contra hn
      have hb := hs i (i,0) hn
      rw [edge_self,norm_zero] at hb
      norm_num at hb
    exact S.local_energy s (i,0) ho _ (edge_self _ _ _) (h.inj i) (h i) (h.dist i)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hloc i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.trans (add_le_of_nonpos_right (orbit_nonpos S h s hs))

end Orbit

end Certificate

end

section

namespace Certificate
variable {d : ℕ} (S : Certificate d)

namespace Orbit

open PackingM.Certificate.Orbit
variable {I L : Type} [Fintype I] [AddCommGroup L]
variable {X : I → (Space d)} {τ : L →+ (Space d)}

theorem total_energy (h : Separated X τ)
    (hb : ∀ i j, Set.Finite {u | ‖edge X τ i (j,u)‖ < 4})
    (hs : ∀ i j, Summable (fun u => S.radial (‖edge X τ i (j,u)‖^2))) :
    ∑ j, ∑ i, ∑' u, S.radial (‖edge X τ i (j,u)‖^2) ≤ Fintype.card I * S.cost := by
  classical
  let s := (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hb i j).toFinset
  have ho (i j : I) (u : L) (hu : u ∉ s) : 4 ≤ ‖edge X τ i (j,u)‖ := by
    apply le_of_not_gt
    intro hlt
    apply hu
    simp only [s,Set.Finite.mem_toFinset]
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hlt⟩⟩
  have h0 : ∀ i p, p ∉ (Finset.univ : Finset I) ×ˢ s → 2 ≤ ‖edge X τ i p‖ := by
    rintro i ⟨j,u⟩ h0
    exact le_trans (by norm_num : (2:ℝ) ≤ 4) (ho i j u (fun hu => h0 (Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩)))
  have hf := finite_energy S h _ h0
  simp only [Finset.sum_product] at hf
  rw [Finset.sum_comm]
  refine le_trans ?_ hf
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  exact truncate _ (hs i j) s (fun u hu => S.exterior _ (ho i j u hu))

end Orbit

end Certificate

end

section

namespace Certificate
variable {d : ℕ} (S : Certificate d)

open SpherePacking SpherePacking.CohnElkies Bornology
open scoped SchwartzMap

namespace Periodic

open PackingM.Certificate.Periodic
variable {P : PeriodicSpherePacking d} {D : Set (Space d)}

theorem bounded_neighbors (x y : reps P D) :
    Set.Finite {u | ‖PackingM.Certificate.Orbit.edge (rep P D) (shift P) x (y,u)‖ < 4} := by
  let c : (Space d) := x.val - y.val
  have : DiscreteTopology (↥(P.lattice : Set (Space d))) := P.lattice_discrete
  have h : Set.Finite (Metric.closedBall c 4 ∩ (P.lattice : Set (Space d))) := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall ?_
    exact P.lattice.toAddSubgroup.isClosed_of_discreteTopology
  have h' := h.preimage (show Set.InjOn (fun u : P.lattice => (u:(Space d))) _ from
    Subtype.val_injective.injOn)
  apply h'.subset
  intro u hu
  change ‖y.val - x.val + (u:(Space d))‖ < 4 at hu
  refine ⟨?_,u.property⟩
  change (u:(Space d)) ∈ Metric.closedBall (x.val - y.val) 4
  rw [Metric.mem_closedBall,dist_eq_norm,show (u:(Space d))-(x.val-y.val)=y.val-x.val+(u:(Space d)) by abel]
  exact hu.le

theorem periodic_energy {f : 𝓢((Space d), ℂ)}
    (hf : ∀ x, (f x).re = S.radial (‖x‖^2)) (hP : P.separation = 1)
    (hB : IsBounded D) (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) (hd : 0 < (d:ℕ)) :
    ∑' (x : reps P D) (y : reps P D) (u : P.lattice),
      (f (x.val-y.val+(u:(Space d)))).re ≤ ↑(P.boundedCenterRepresentativeCount hd hB) * S.cost := by
  let : Fintype (reps P D) := P.instFintypeBoundedCenterRepresentatives hd hB
  have hs (i j : reps P D) :
      Summable (fun u => S.radial (‖PackingM.Certificate.Orbit.edge (rep P D) (shift P) i (j,u)‖^2)) := by
    have h := summable_lattice_shift_real_parts P.lattice f (j.val-i.val)
    simp only [hf] at h
    exact h
  have H := Orbit.total_energy S (separated hP hD) (bounded_neighbors (P:=P) (D:=D)) hs
  simp only [tsum_fintype,hf,PeriodicSpherePacking.boundedCenterRepresentativeCount]
  exact H

end Periodic

end Certificate

end

section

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

end
end PackingStudy.Budget
