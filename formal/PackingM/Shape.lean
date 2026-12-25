module

public import PackingM.Matrix

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Harmonic Mixed

def cosine (x y z : ℝ) := (x+y-z)/(2*Real.sqrt x*Real.sqrt y)

theorem cosine_comm (x y z : ℝ) : cosine x y z = cosine y x z := by
  unfold cosine
  rw [add_comm x y,mul_right_comm (2:ℝ)]

/-- The scalar weight and shape argument are evaluated on squared distances. -/
structure Shape where
  T : Terms
  W : ℝ → ℝ
  U : ℝ → ℝ

namespace Shape

variable (A : Shape) (x y z : ℝ)

def corner := A.W x * A.W y * A.T.phi.val (cosine x y z) (A.U x) (A.U y)
def amount := A.corner x y z + A.corner z x y + A.corner y z x
def diag := A.W x * A.W x * A.T.phi.val 1 (A.U x) (A.U x) +
    2 * A.W x * A.T.origin (A.U x)

theorem corner_comm : A.corner x y z = A.corner y x z := by
  rw [corner,corner,cosine_comm,mul_comm (A.W x),Six.symm]

theorem rotate : A.amount x y z = A.amount z x y := by
  unfold amount
  ring

theorem flip : A.amount x y z = A.amount y x z := by
  unfold amount
  rw [A.corner_comm y x z,A.corner_comm z y x,A.corner_comm x z y]
  ring

def Interior (R : ℝ) : Prop := ∀ {a b c : ℝ}, 1 ≤ a → a ≤ b → b ≤ c → c ≤ R →
    A.amount a b c ≤ 0

/-- Only the smallest of the three cosines needs a lower bound in this test. -/
def Ordered : Prop := ∀ {a b c : ℝ}, 1 ≤ a → a ≤ b → b ≤ c → -1 ≤ cosine a b c →
    A.amount a b c ≤ 0

theorem ordered {R : ℝ} (h : A.Interior R)
    (hw : ∀ a, 1 ≤ a → 0 ≤ A.W a)
    (hz : ∀ a, R < a → A.W a = 0)
    (hn : ∀ a b s, 1 ≤ a → a ≤ b → b ≤ R → -1 ≤ s → s ≤ 1/2 →
      A.T.phi.val s (A.U a) (A.U b) ≤ 0) : A.Ordered := by
  intro a b c ha hab hbc hs
  rcases le_or_gt c R with hc | hc
  · exact h ha hab hbc hc
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  rw [amount,corner,corner,corner,hz c hc,zero_mul,zero_mul,mul_zero,zero_mul,add_zero,add_zero]
  rcases le_or_gt b R with hb | hb
  · apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw a ha) (hw b (ha.trans hab)))
    apply hn a b _ ha hab hb hs
    rw [cosine,div_le_iff₀ (by positivity)]
    have hq : Real.sqrt a * Real.sqrt a ≤ Real.sqrt a * Real.sqrt b :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt ha0.le] at hq
    linarith
  · rw [hz b hb,mul_zero,zero_mul]

private theorem pair (h : A.Ordered)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (hs : -1 ≤ cosine x y z) : A.amount x y z ≤ 0 := by
  rcases le_total x y with hxy | hyx
  · exact h hx hxy hyz hs
  rw [A.flip]
  rw [cosine_comm] at hs
  exact h hy hyx hxz hs

theorem apply_ordered (h : A.Ordered) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : -1 ≤ cosine x y z) (hzx : -1 ≤ cosine z x y) (hyz : -1 ≤ cosine y z x) :
    A.amount x y z ≤ 0 := by
  rcases le_total x y with a | a
  · rcases le_total y z with b | b
    · exact A.pair x y z h hx hy (a.trans b) b hxy
    rw [A.rotate]
    exact A.pair z x y h hz hx b a hzx
  · rcases le_total x z with b | b
    · exact A.pair x y z h hx hy b (a.trans b) hxy
    rw [← A.rotate y z x]
    exact A.pair y z x h hy hz a b hyz

end Shape

end
end PackingM
