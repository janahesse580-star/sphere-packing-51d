module

public import PackingM.Orbits
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)

namespace Orbit

/-- Finite support of a single summand suffices. The support need not be
invariant under the permutation, and no freeness of its action is needed. -/
theorem reindex_three {A : Type} (r : A ≃ A) (F : A → ℝ) (s : Finset A)
    (hs : ∀ w, w ∉ s → F w = 0)
    (ha : ∀ w, F w + F (r w) + F (r.symm w) ≤ 0) :
    ∑ w ∈ s, F w ≤ 0 := by
  have h0 : Summable F := summable_of_ne_finset_zero hs
  have h1 : Summable (fun w => F (r w)) := r.summable_iff.mpr h0
  have h2 : Summable (fun w => F (r.symm w)) := r.symm.summable_iff.mpr h0
  have h : (∑' w, (F w + F (r w) + F (r.symm w))) ≤ 0 := tsum_nonpos ha
  rw [(h0.add h1).tsum_add h2,h0.tsum_add h1,r.tsum_eq F,r.symm.tsum_eq F,
    tsum_eq_sum hs] at h
  linarith only [h]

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
    exact S.local_energy s (i,0) ho _ (edge_self _ _ _) (h.inj i) (h i)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hloc i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.trans (add_le_of_nonpos_right (orbit_nonpos S h s hs))

end Orbit

end Certificate

end
end PackingM
