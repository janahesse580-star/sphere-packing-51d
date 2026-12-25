module

public import PackingBase.IntegerStep
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Harmonic

def coeffs (d : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | j+1 => step d j 0 ((d:ℤ)+2*j-2) 0 (coeffs d j)

theorem Gram.zonal (d j : ℕ) : Gram (series (d:=d) j 0 (coeffs d j)) := by
  induction j with
  | zero =>
    have h : series (d:=d) 0 0 (coeffs d 0) = fun _ _ => 1 := by
      ext x y
      simp [coeffs,series,piece,term]
    rw [h]
    exact Gram.one
  | succ j ih =>
    rw [coeffs]
    exact ih.step _

def blend (d j : ℕ) : List ℕ → Vec d → Vec d → ℝ
  | [] => fun _ _ => 0
  | b::t => fun x y => b * series j 0 (coeffs d j) x y + blend d (j+1) t x y

variable {E : Type} {K H : E → E → ℝ}

theorem Gram.zero : Gram (fun _ _ : E => (0:ℝ)) := by
  exact ⟨Unit,inferInstance,fun _ _ => 0,by simp⟩

theorem Gram.add (h : Gram K) (g : Gram H) : Gram (fun x y => K x y + H x y) := by
  obtain ⟨I,instI,F,hF⟩ := h
  obtain ⟨J,instJ,G,hG⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim F G,?_⟩
  intro x y
  dsimp only
  rw [Fintype.sum_sum_type,hF,hG]
  rfl

theorem Gram.scale (h : Gram K) {a : ℝ} (ha : 0 ≤ a) :
    Gram (fun x y => a*K x y) := by
  obtain ⟨I,inst,F,hF⟩ := h
  refine ⟨I,inst,fun i x => Real.sqrt a * F i x,?_⟩
  intro x y
  dsimp only
  rw [hF,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_mul_mul_comm (Real.sqrt a) _ (Real.sqrt a),Real.mul_self_sqrt ha]

theorem Gram.blended (d j : ℕ) (bs : List ℕ) : Gram (blend d j bs) := by
  induction bs generalizing j with
  | nil => exact Gram.zero
  | cons b t ih =>
    rw [blend]
    exact ((Gram.zonal d j).scale (Nat.cast_nonneg b)).add (ih (j+1))

theorem Gram.weights (h : Gram K) {A : Type} (z : A → E) (b : A → ℝ) :
    Gram (fun x y => b x * b y * K (z x) (z y)) := by
  obtain ⟨I,inst,F,hF⟩ := h
  refine ⟨I,inst,fun i x => b x * F i (z x),?_⟩
  intro x y
  dsimp only
  rw [hF,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem Gram.nonnegative (h : Gram K) {A : Type} (s : Finset A) (z : A → E) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, K (z i) (z j) := by
  obtain ⟨I,inst,F,hF⟩ := h
  have he : (∑ i ∈ s, ∑ j ∈ s, K (z i) (z j)) =
      ∑ k, (∑ i ∈ s, F k (z i))^2 := by
    simp only [hF,sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [he]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Harmonic

end
end PackingBase
