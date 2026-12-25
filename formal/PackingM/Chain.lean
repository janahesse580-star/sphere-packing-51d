module

public import PackingBase.Form
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

/-- Integer-coefficient Horner evaluation in ascending coefficient order. -/
def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | z::zs => z + x * horner x zs

theorem eval_poly (x : ℝ) (a : Form) (zs : List ℤ) :
    Form.eval x (Form.poly a zs) = horner (Form.eval x a) zs := by
  induction zs with
  | nil => simp [Form.poly,Form.eval,horner]
  | cons z zs ih => rw [Form.poly,Form.eval,Form.eval,Form.eval,ih,horner]



/-- Coefficient update for either side of the Fourier transform.
Here a is the incoming constant, k is the current coefficient index.
For (b,σ) = (0,2) it gives a + 2 X (P-P').
For (b,σ) = (d,-2) it gives a + (d-2X) P + 2 X P'. -/
def advance (b σ : ℤ) (k : ℕ) (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | c::cs => (a+(b-σ*k)*c)::advance b σ (k+1) (σ*c) cs

def chain (b σ : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::as => advance b σ 0 a (chain b σ as)

def prime (s : ℝ) : List ℤ → ℝ
  | [] => 0
  | _::cs => horner s cs + s * prime s cs

theorem horner_deriv (cs : List ℤ) (s : ℝ) :
    HasDerivAt (fun z => horner z cs) (prime s cs) s := by
  induction cs with
  | nil => simp only [horner,prime]; exact hasDerivAt_const _ _
  | cons c cs ih =>
    simp only [horner,prime]
    simpa only [one_mul] using ((hasDerivAt_id' s).fun_mul ih).const_add (c:ℝ)

theorem advance_value (b σ a : ℤ) (k : ℕ) (cs : List ℤ) (x : ℝ) :
    horner x (advance b σ k a cs) =
      a + ((b:ℝ)-σ*k+σ*x) * horner x cs - σ*x*prime x cs := by
  induction cs generalizing a k with
  | nil => simp [advance,horner,prime]
  | cons c cs ih =>
    rw [advance,horner,ih,horner,prime]
    push_cast
    ring

def basisPoly (c b : ℝ) (cs : List ℤ) (s : ℝ) :=
  c * Real.exp (-(b*s)) * horner (b*s) cs

def basisPrime (c b : ℝ) (cs : List ℤ) (s : ℝ) :=
  c * Real.exp (-(b*s)) * b * (prime (b*s) cs - horner (b*s) cs)

theorem basisDeriv (c b : ℝ) (cs : List ℤ) (s : ℝ) :
    HasDerivAt (basisPoly c b cs) (basisPrime c b cs s) s := by
  have h1 : HasDerivAt (fun z : ℝ => b*z) b s := by simpa using (hasDerivAt_id' s).const_mul b
  have h2 := ((h1.neg.exp).const_mul c).fun_mul ((horner_deriv cs _).comp s h1)
  apply h2.congr_deriv
  simp only [Function.comp_apply,Pi.neg_apply,basisPrime]
  ring

theorem advance_basis (b σ a : ℤ) (cs : List ℤ) (c r s : ℝ) :
    basisPoly c r (advance b σ 0 a cs) s =
      a * (c * Real.exp (-(r*s))) + b * basisPoly c r cs s -
      σ * basisPrime c r cs s * s := by
  unfold basisPoly basisPrime
  rw [advance_value]
  push_cast
  ring

end
end PackingM
