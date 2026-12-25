module

public import PackingM.Multiply

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
namespace J

def pos (x : ℕ) := x ⊟ B

theorem diag_le {u : ℝ} (hu : |u| ≤ 1) (a : ℕ) : val a * (u*u) ≤ raw (pos a) := by
  rcases le_total a B with h | h
  · apply le_trans _ (raw_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) sr.le) (mul_self_nonneg _)
  have e : val a = raw (pos a) := by
    change val a = raw (a-B)
    rw [raw,Nat.cast_sub h,val]
  rw [e]
  exact mul_le_of_le_one_right (raw_nonneg _) (le_of_abs_le (Point.prod hu hu))

def above (a : J) := pos a.xx ⊞ pos a.yy ⊞ pos a.zz ⊞ mag a.xy ⊞ mag a.xz ⊞ mag a.yz

theorem quad_upper (a : J) (p : Point) : a.real.quad p ≤ raw a.above := by
  change a.real.quad p ≤ raw (pos a.xx + pos a.yy + pos a.zz + mag a.xy + mag a.xz + mag a.yz)
  simp only [raw_add,raw_mag]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (diag_le p.hx a.xx) (diag_le p.hy a.yy)) (diag_le p.hz a.zz))
    (le_of_abs_le (once (self _) (Point.prod p.hx p.hy))))
    (le_of_abs_le (once (self _) (Point.prod p.hx p.hz))))
    (le_of_abs_le (once (self _) (Point.prod p.hy p.hz)))

def test (a : J) := a.ok && decide (a.c ⊞ a.lin ⊞ a.above ⊞ a.e ≤ B)

theorem Holds.nonpos {p : Point} {a : J} {x : ℝ} (h : a.Holds p x) (ht : a.test = true) :
    x ≤ 0 := by
  change (a.ok && decide (a.c + a.lin + a.above + a.e ≤ B)) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  have hr := raw_mono ht.2
  rw [raw_add,raw_add,raw_add,raw_lin] at hr
  have he := le_of_abs_le (h ht.1)
  rw [Q.value,show a.real.c=raw a.c - raw B by change val a.c = _;rw [val,sub_div,raw,raw]] at he
  linarith only [he,hr,a.quad_upper p,le_of_abs_le (a.real.line_le p)]

theorem holds_if {a : J} {p : Point} {x : ℝ}
    (h : a.ok = true → a.Holds p x) : a.Holds p x := fun ok => h ok ok

namespace Tests
theorem add_under : ((number 1).add (number 1)).ok = false := by decide +kernel
theorem sub_under : ((number B).sub (number (B*3))).ok = false := by decide +kernel
theorem prod_under : ((number 1).mul (number (B*2))).ok = false := by decide +kernel
theorem inherit_under : (((number 1).add (number 1)).mul zero).test = false := by decide +kernel
theorem rounding_at_zero : (zero.mul zero).test = false := by decide +kernel
theorem exact_zero : (one.sub one).test = true := by decide +kernel
theorem below_zero : ((zero.sub one).mul one).test = true := by decide +kernel
theorem above_zero : (one.mul one).test = false := by decide +kernel
end Tests
end J

#print axioms J.Holds.nonpos
#print axioms J.Holds.mul
#print axioms J.Tests.inherit_under

end Dyadic

end
end PackingM
