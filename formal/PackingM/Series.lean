module

public import PackingM.Horner
public import PackingBase.Squares
public import PackingM.Chain

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
open PackingBase Form

/-- Rational polynomial and a dyadic approximation to each coefficient.
The relation is checked once, independently of the subdivision tree. -/
structure Series where
  exacts : List ℤ
  divisor : ℕ
  data : List ℕ

namespace Series
def check (d : ℕ) : List ℤ → List ℕ → Bool
  | [], [] => true
  | a::as', b::bs => decide (|a*(S:ℤ) - ((b:ℤ)-B)*d| ≤ (d:ℤ)) && check d as' bs
  | _, _ => false

theorem near (x : ℝ) {d : ℕ} {as' : List ℤ} {bs : List ℕ} (hd : 0 < d)
    (h : check d as' bs = true) : J.Near x bs (horner x as'/d) := by
  induction as' generalizing bs with
  | nil =>
    cases bs with
    | nil => rw [horner,zero_div]; exact J.Near.empty
    | cons => simp [check] at h
  | cons a t ih =>
    cases bs with
    | nil => simp [check] at h
    | cons b u =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [horner,add_div,mul_div_assoc]
      apply J.Near.push _ (ih h.2)
      have ht : |(a:ℝ)*S - ((b:ℝ)-B)*d| ≤ (d:ℝ) := by exact_mod_cast h.1
      have hs := sr
      have hdp : (0:ℝ) < d := Nat.cast_pos.mpr hd
      rw [val,div_sub_div _ _ hdp.ne' hs.ne',abs_div,abs_of_pos (mul_pos hdp hs),
        tick,div_le_div_iff₀ (mul_pos hdp hs) hs,one_mul]
      rw [mul_comm ((b:ℝ)-B) (d:ℝ)] at ht
      exact mul_le_mul_of_nonneg_right ht hs.le

variable (u : Series)

def base (n : ℕ) := (Form.num ((n:ℤ)-B)).frac S
def center (n : ℕ) := var.add (base n).neg
def form (n : ℕ) := (Form.poly (center n) u.exacts).frac u.divisor

theorem eval_center (n : ℕ) (x : ℝ) : eval x (center n) = x - val n := by
  rw [center,base,eval,eval,eval,eval,eval,val,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    sub_eq_add_neg x]

def good := decide (0 < u.divisor) && check u.divisor u.exacts u.data
def agrees (n : ℕ) (f : Form) :=
  u.good && Verified (2^16384) (u.form n) f

def apply (a : J) (n : ℕ) : J :=
  match u.data with
  | [] => J.zero
  | _::_ => a.poly n u.data

theorem verified {n : ℕ} {f : Form} {a : J} {t : Point} {x : ℝ}
    (h : u.agrees n f = true) (ha : a.Holds t x) : (u.apply a n).Holds t (eval x f) := by
  simp only [agrees,good,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← identity h.2,form,eval,eval_poly,eval_center]
  have hn := near (x-val n) h.1.1 h.1.2
  unfold apply
  cases hd : u.data with
  | nil =>
    rw [hd] at hn
    generalize horner (x-val n) u.exacts / ↑u.divisor = z at *
    cases hn
    exact J.zero_ok
  | cons b r =>
    rw [hd] at hn
    exact ha.poly hn

end Series

end Dyadic

end
end PackingM
