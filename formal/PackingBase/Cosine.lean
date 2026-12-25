module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
namespace PackingBase

noncomputable section

/-- Cosine opposite side x, evaluated from positive side lengths. -/
def cosv (x y z : ℝ) : ℝ := (y^2 + z^2 - x^2) / (2*y*z)

end
end PackingBase
