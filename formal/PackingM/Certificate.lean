module

public import PackingBase.Profile
public import PackingBase.UnitSphere
public import PackingM.Chain
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Harmonic

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Data for a Fourier-positive scalar pair plus an arbitrary compactly
supported Gram kernel with cyclic cancellation. -/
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
  diagonal : ∀ {u : Space d}, 1 ≤ ‖u‖ →
    Real.exp (-(a*‖u‖^2)) * A (a*‖u‖^2) + (K u u + K u 0 + K 0 u) ≤ 0
  charge_pos : 0 ≤ K 0 0
  freq_pos : ∀ x, 0 ≤ x → 0 ≤ B x
  a_zero_pos : 0 < A 0
  b_zero_pos : 0 < B 0
  expandA : ∀ x, A x = horner x (chain 0 2 weights) / den
  expandB : ∀ x, B x = horner x (chain d (-2) weights) / den

namespace Certificate
variable {d : ℕ} (S : Certificate d)

def radial (s : ℝ) := Real.exp (-(S.a*s)) * S.A (S.a*s)

def cost : ℝ := S.A 0 + S.K 0 0

theorem cost_pos : 0 < S.cost :=
  add_pos_of_pos_of_nonneg S.a_zero_pos S.charge_pos

theorem a_pos : 0 < S.a := lt_of_lt_of_le zero_lt_one S.a_ge

theorem K_nonnegative {ι : Type} (s : Finset ι) (z : ι → Space d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, S.K (z i) (z j) := S.gram.nonnegative s z

theorem K_symm (x y : Space d) : S.K x y = S.K y x := by
  obtain ⟨I,inst,F,hF⟩ := S.gram
  rw [hF,hF]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem K_corr {u : Space d} (hu : 1 ≤ ‖u‖) :
    S.radial (‖u‖^2) + (S.K u u + S.K u 0 + S.K 0 u) ≤ 0 := S.diagonal hu

theorem origin_cost : S.radial (‖(0:Space d)‖^2) + S.K 0 0 = S.cost := by
  simp [radial,cost]

end Certificate

end
end PackingM
