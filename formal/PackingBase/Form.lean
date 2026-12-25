module

public import PackingBase.Scale

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

/-- One-variable expressions with rational constants. No division by a
variable is allowed. Division by a natural number uses Lean's usual real
division, including its total convention at zero. -/
inductive Form where
  | var
  | num (z : ℤ)
  | neg (a : Form)
  | add (a b : Form)
  | mul (a b : Form)
  | pow (a : Form) (j : ℕ)
  | frac (a : Form) (k : ℕ)

namespace Form

def eval (x : ℝ) : Form → ℝ
  | var => x
  | num z => z
  | neg a => -eval x a
  | add a b => eval x a + eval x b
  | mul a b => eval x a * eval x b
  | pow a j => eval x a ^ j
  | frac a k => eval x a / k

def code (n : ℕ) : Form → Enc
  | var => Enc.var n
  | num z => Enc.num z
  | neg a => (code n a).neg
  | add a b => (code n a).add (code n b)
  | mul a b => (code n a).mul (code n b)
  | pow a j => (code n a).pow j
  | frac a k => (code n a).frac k

theorem sound (n : ℕ) (x : ℝ) (a : Form) :
    Enc.Sound n x (eval x a) (code n a) := by
  induction a with
  | var => exact Enc.Sound.var n x
  | num z => exact Enc.Sound.num n x z
  | neg _ ih => exact ih.neg
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | pow _ j ih => exact ih.pow j
  | frac _ k ih => exact ih.frac k

def Verified (n : ℕ) (a b : Form) : Bool :=
  let s := code n (a.add b.neg)
  decide (s.value = 0) && decide (s.mass < n)

theorem identity {n : ℕ} {a b : Form} (h : Verified n a b = true) (x : ℝ) :
    eval x a = eval x b := by
  simp only [Verified,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := (sound n x (a.add b.neg)).zero h.1 h.2
  rw [eval,eval,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

/-- Ordinary coefficient arrays are given in ascending order. -/
def poly (a : Form) : List ℤ → Form
  | [] => num 0
  | c::t => add (num c) (mul a (poly a t))

/-- Homogeneous evaluation in (a,b), with a in ascending powers. -/
def hom (a b : Form) : List ℤ → Form
  | [] => num 0
  | c::t => add (mul (num c) (pow b t.length)) (mul a (hom a b t))

end Form

end
end PackingBase
