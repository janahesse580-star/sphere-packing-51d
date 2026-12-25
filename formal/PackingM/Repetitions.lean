module

public import PackingM.Certificate

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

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
    (hinj : Function.Injective z) (hs : ∀ i, i ≠ o → 1 ≤ ‖z i‖) :
    ∑ i ∈ s, S.radial (‖z i‖^2) ≤
      S.cost + ∑ i ∈ s, ∑ j ∈ s, S.strictK (z i) (z j) := by
  let f := fun i => S.radial (‖z i‖^2)
  let e := fun i => ∑ j ∈ s, S.K (z i) (z j)
  let r := fun i => ∑ j ∈ s, S.strictK (z i) (z j)
  let b := fun i => S.K 0 (z i)
  have hsum : ∑ i ∈ s.erase o, (f i + e i + b i) ≤ ∑ i ∈ s.erase o, r i := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hh : e i = r i + S.K (z i) (z i) + S.K (z i) 0 := S.sum_row s o ho z hz hinj i hi
    have hc := S.K_corr (hs i (Finset.mem_erase.mp hi).1)
    dsimp only [f,b]
    linarith only [hh,hc]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have ho1 : f o + b o = S.cost := by simp only [f,b,hz,S.origin_cost]
  have ho2 : e o = ∑ i ∈ s, b i := by simp only [e,b,hz]
  have ho3 : r o = 0 := by simp [r,hz,strictK]
  have hpsd : 0 ≤ ∑ i ∈ s, e i := S.K_nonnegative s z
  change ∑ i ∈ s, f i ≤ S.cost + ∑ i ∈ s, r i
  linarith only [hsum,hpsd,ho1,ho2,ho3,Finset.sum_erase_add s f ho,
    Finset.sum_erase_add s b ho,Finset.sum_erase_add s e ho,Finset.sum_erase_add s r ho]

end Certificate

end
end PackingM
