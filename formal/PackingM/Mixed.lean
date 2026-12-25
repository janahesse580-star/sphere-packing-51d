module

public import PackingM.Rows

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form

namespace Mixed

def O := lift Row.o
def X := lift Row.a
def Y := lift Row.b
def Z := lift Row.c

def vector (w u : ℝ) : F := fun x => w*(X x+u*Y x+u^2*Z x)

theorem inner_symm (a b : F) (r : Rows) : innerB a b r = innerB b a r := by
  induction r with
  | nil => rfl
  | cons h r ih => rw [innerB,innerB,ih,mul_comm (a h)]

theorem inner_v (w u : ℝ) (b : F) (r : Rows) :
    innerB (vector w u) b r = w*(innerB X b r+u*innerB Y b r+u^2*innerB Z b r) := by
  induction r with
  | nil => simp [innerB]
  | cons h r ih =>
    simp only [innerB,ih,vector]
    ring

variable (d : ℕ) (t : ℝ) (j : ℕ) (R : Blocks)

theorem flip (a b : F) : mix d t a b j R = mix d t b a j R := by
  induction R generalizing j with
  | nil => rfl
  | cons r R ih => rw [mix,mix,ih,inner_symm]

theorem left (w u : ℝ) (b : F) :
    mix d t (vector w u) b j R =
      w*(mix d t X b j R+u*mix d t Y b j R+u^2*mix d t Z b j R) := by
  induction R generalizing j with
  | nil => simp [mix]
  | cons r R ih =>
    simp only [mix,inner_v,ih]
    ring

theorem right (w u : ℝ) (a : F) :
    mix d t a (vector w u) j R =
      w*(mix d t a X j R+u*mix d t a Y j R+u^2*mix d t a Z j R) := by
  rw [flip,left,flip d t j R X,flip d t j R Y,flip d t j R Z]

structure Poly where
  num : List ℤ
  den : ℕ

def Poly.val (p : Poly) (x : ℝ) := horner x p.num / p.den
def Poly.form (p : Poly) (x : Form) := (poly x p.num).frac p.den

theorem Poly.ev (p : Poly) (x : Form) (t : ℝ) :
    eval t (p.form x) = p.val (eval t x) := by
  rw [Poly.form,eval,eval_poly,Poly.val]

structure Six where
  xx : Poly
  xy : Poly
  xz : Poly
  yy : Poly
  yz : Poly
  zz : Poly

def Six.val (p : Six) (s u v : ℝ) :=
  p.xx.val s + p.xy.val s * (u+v) + p.xz.val s * (u^2+v^2) +
    p.yy.val s * (u*v) + p.yz.val s * (u*v)*(u+v) + p.zz.val s * (u*v)^2

theorem Six.symm (p : Six) (s u v : ℝ) : p.val s u v = p.val s v u := by
  unfold Six.val
  ring

/-- These signed rationals may be zero. The function is total by the
standard division convention. The original input denominators are positive. -/
structure Value where
  n : ℤ
  d : ℕ

def Value.val (a : Value) : ℝ := (a.n:ℝ)/a.d
def Value.form (a : Value) := (Form.num a.n).frac a.d
theorem Value.ev (a : Value) (x : ℝ) : eval x a.form = a.val := by rw [Value.form,eval,eval,Value.val]

structure Terms where
  rows : Blocks
  den : ℕ
  charge : Value
  cx : Value
  cy : Value
  cz : Value
  phi : Six

def Terms.origin (a : Terms) (u : ℝ) := a.cx.val+u*a.cy.val+u^2*a.cz.val

def Terms.entry (a : Terms) (n : ℕ) (p q : Row → ℤ) :=
  (tableF n p q 0 a.rows).frac a.den

theorem Terms.agrees {a : Terms} {n b : ℕ} {p q : Row → ℤ} {f : Form}
    (h : Verified b (a.entry n p q) f = true) (s : ℝ) :
    mix n s (lift p) (lift q) 0 a.rows / a.den = eval s f := by
  have hh := identity h s
  rwa [entry,eval,table_ev] at hh

end Mixed

end
end PackingM
