module

public import PackingM.OrbitEnergy

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)

namespace Orbit

theorem truncate {L : Type} (f : L → ℝ) (h : Summable f)
    (s : Finset L) (hn : ∀ u, u ∉ s → f u ≤ 0) :
    ∑' u, f u ≤ ∑ u ∈ s, f u := by
  classical
  let g := fun u => if u ∈ s then f u else 0
  have hg : ∀ u, u ∉ s → g u = 0 := fun u hu => ite_eq_right hu
  have hs : Summable g := summable_of_ne_finset_zero hg
  have hl : ∀ u, f u ≤ g u := by
    intro u
    unfold g
    split
    · exact le_rfl
    next hu => exact hn u hu
  have hh := h.tsum_le_tsum hl hs
  rw [tsum_eq_sum hg] at hh
  exact hh.trans_eq (Finset.sum_congr rfl fun u hu => ite_eq_left hu)

theorem exterior_sign (u : (Space d)) (hu : 2 ≤ ‖u‖) : S.radial (‖u‖^2) ≤ 0 := by
  have hc := S.K_corr (u:=u) (by linarith)
  rw [S.K_symm 0 u,S.K_cutoff hu,S.K_cutoff hu,zero_add,zero_add,add_zero] at hc
  exact hc

variable {I L : Type} [Fintype I] [AddCommGroup L]
variable {X : I → (Space d)} {τ : L →+ (Space d)}

theorem total_energy (h : Separated X τ)
    (hb : ∀ i j, Set.Finite {u | ‖edge X τ i (j,u)‖ < 2})
    (hs : ∀ i j, Summable (fun u => S.radial (‖edge X τ i (j,u)‖^2))) :
    ∑ j, ∑ i, ∑' u, S.radial (‖edge X τ i (j,u)‖^2) ≤ Fintype.card I * S.cost := by
  classical
  let s := (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hb i j).toFinset
  have ho (i j : I) (u : L) (hu : u ∉ s) : 2 ≤ ‖edge X τ i (j,u)‖ := by
    apply le_of_not_gt
    intro hlt
    apply hu
    simp only [s,Set.Finite.mem_toFinset]
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hlt⟩⟩
  have h0 : ∀ i p, p ∉ (Finset.univ : Finset I) ×ˢ s → 2 ≤ ‖edge X τ i p‖ := by
    rintro i ⟨j,u⟩ h0
    exact ho i j u (fun hu => h0 (Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩))
  have hf := finite_energy S h _ h0
  simp only [Finset.sum_product] at hf
  rw [Finset.sum_comm]
  refine le_trans ?_ hf
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  exact truncate _ (hs i j) s (fun u hu => exterior_sign S _ (ho i j u hu))

end Orbit

end Certificate

end
end PackingM
