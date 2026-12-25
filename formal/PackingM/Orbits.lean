module

public import PackingM.Repetitions

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ} (S : Certificate d)

/-! Anchors are period representatives. A neighbor is a representative
together with a lattice translation. The orbit argument works for any
additive translation group. -/
namespace Orbit

variable {I L : Type} [AddCommGroup L]
abbrev Triple (I L : Type) := I × (I × L) × (I × L)

def rot : Triple I L ≃ Triple I L where
  toFun
    | (i,(j,u),(k,v)) => (j,(k,v-u),(i,-u))
  invFun
    | (i,(j,u),(k,v)) => (k,(i,-v),(j,u-v))
  left_inv := by
    rintro ⟨i,⟨j,u⟩,⟨k,v⟩⟩
    simp
  right_inv := by
    rintro ⟨i,⟨j,u⟩,⟨k,v⟩⟩
    simp

variable (X : I → (Space d)) (τ : L →+ (Space d))

def edge (i : I) (p : I × L) := X p.1 - X i + τ p.2

theorem edge_self (i : I) : edge X τ i (i,0) = 0 := by simp [edge]

theorem edge_sub (i : I) (p q : I × L) :
    edge X τ i p - edge X τ i q = edge X τ q.1 (p.1,p.2-q.2) := by
  simp only [edge,map_sub]
  abel

def Separated : Prop := ∀ i p, p ≠ (i,0) → 1 ≤ ‖edge X τ i p‖

variable {X τ}

theorem Separated.dist (h : Separated X τ) (i : I) (p q : I × L) (hpq : p ≠ q) :
    1 ≤ ‖edge X τ i p - edge X τ i q‖ := by
  rw [edge_sub]
  apply h
  intro he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact hpq (Prod.ext h1 (sub_eq_zero.mp h2))

theorem Separated.inj (h : Separated X τ) (i : I) : Function.Injective (edge X τ i) := by
  intro p q he
  by_contra hne
  have hh := h.dist i p q hne
  rw [he,sub_self,norm_zero] at hh
  norm_num at hh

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
end PackingM
