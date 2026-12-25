module

public import PackingM.Box

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
abbrev UnitArg (x : ℝ) := 0 ≤ x ∧ x ≤ 1

def Target (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : Prop :=
  UnitArg x → UnitArg y → UnitArg z → F x y z ≤ 0

theorem all_unit {F : ℝ → ℝ → ℝ → ℝ} (h : Box.unit.Covers (Target F)) {x y z : ℝ}
    (a : UnitArg x) (b : UnitArg y) (c : UnitArg z) : F x y z ≤ 0 :=
  h x y z ((Span.unit_iff x).mpr a) ((Span.unit_iff y).mpr b)
    ((Span.unit_iff z).mpr c) a b c

/-- Tree shapes and all numeric hints are data. A missing half cannot be accepted. -/
inductive Tree (α : Type) where
  | leaf (value : α)
  | x (l r : Tree α)
  | y (l r : Tree α)
  | z (l r : Tree α)

namespace Tree
variable {α : Type} (f : Box → α → Bool)

def verify (d : Box) : Tree α → Bool
  | leaf a => f d a
  | x l r => verify { d with x := d.x.left } l && verify { d with x := d.x.right } r
  | y l r => verify { d with y := d.y.left } l && verify { d with y := d.y.right } r
  | z l r => verify { d with z := d.z.left } l && verify { d with z := d.z.right } r

theorem sound {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ d a, f d a = true → d.Covers P)
    (d : Box) (t : Tree α) (v : verify f d t = true) : d.Covers P := by
  induction t generalizing d with
  | leaf a => exact h _ _ v
  | x l r hl hr =>
    rw [verify,Bool.and_eq_true] at v
    exact d.splitX (hl _ v.1) (hr _ v.2)
  | y l r hl hr =>
    rw [verify,Bool.and_eq_true] at v
    exact d.splitY (hl _ v.1) (hr _ v.2)
  | z l r hl hr =>
    rw [verify,Bool.and_eq_true] at v
    exact d.splitZ (hl _ v.1) (hr _ v.2)

end Tree

namespace Tests
example : Tree.verify (fun _ (b : Bool) => b) Box.unit (.z (.leaf true) (.leaf false)) = false :=
  by decide +kernel
example : Tree.verify (fun _ (b : Bool) => b) Box.unit (.x (.y (.leaf true) (.leaf false))
    (.leaf true)) = false := by decide +kernel
end Tests

end Dyadic

end
end PackingM
