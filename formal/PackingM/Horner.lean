module

public import PackingM.Compose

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

/-- A true Horner recurrence with rounded coefficients and a single
absolute error term accounting for all orders from the cubic onwards. -/
theorem step_math {x z b d r u e c l q : ℝ}
    (h : |x - ((q*z+l)*z+c)| ≤ e)
    (hz : |z| ≤ r) (hu : |z|^3 ≤ u) :
    |b+(d+z)*x - (((d*q+l)*z+(d*l+c))*z+(d*c+b))| ≤
      (|d|+r)*e + |q| * u := by
  have g := band (times (band (self d) hz) h)
    (times (self q) (show |z^3| ≤ u by rw [abs_pow]; exact hu))
  refine le_trans (le_of_eq ?_) g
  congr 1
  ring

theorem approx_step {x z b : ℝ} {d r u e c l q a : ℕ}
    (h : |x - ((val q*z+val l)*z+val c)| ≤ raw e)
    (hb : |b-val a| ≤ tick) (hz : |z| ≤ raw r) (hr : raw r ≤ 1) (hu : |z|^3 ≤ raw u)
    (hc : 0 < madd d c a) (hl : 0 < madd d l c) (hq : 0 < madd d q l) :
    |b+(val d+z)*x - ((val (madd d q l)*z+val (madd d l c))*z+val (madd d c a))| ≤
      raw (((mag d+r)*e+mag q*u)/S+5) := by
  have hh : |val d*val c+b-val (madd d c a)| ≤ tick+tick := by
    have g := band hb (madd_val hc)
    rw [show (b-val a)+(val d*val c+val a-val (madd d c a)) =
      val d*val c+b-val (madd d c a) by ring] at g
    exact g
  have he := approx_quad (step_math (d:=val d) (b:=b) h hz hu)
    (hz.trans hr) hh (madd_val hl) (madd_val hq)
  have t := error_ceil ((mag d+r)*e+mag q*u) 4
  rw [Nat.cast_ofNat] at t
  refine he.trans (le_trans (le_of_eq ?_) t)
  rw [← raw_mag,← raw_mag]
  simp only [raw,Nat.cast_add,Nat.cast_mul]
  ring

structure H where
  c : ℕ
  l : ℕ
  q : ℕ
  e : ℕ
  ok : Bool

def H.step (d r u : ℕ) (v : H) (a : ℕ) : H :=
  let c := madd d v.c a
  let l := madd d v.l v.c
  let q := madd d v.q v.l
  ⟨c,l,q,((mag d ⊞ r) ⊠ v.e ⊞ mag v.q ⊠ u) ⊘ S ⊞ 5,
      v.ok && decide (0 < c ⊠ l ⊠ q)⟩

def run (d r u : ℕ) : List ℕ → H
  | [] => ⟨B,B,B,0,true⟩
  | a::tail => (run d r u tail).step d r u a

inductive Near (x : ℝ) : List ℕ → ℝ → Prop where
  | empty : Near x [] 0
  | push {b a t y} : |b-val a| ≤ tick → Near x t y → Near x (a::t) (b+x*y)

theorem run_ok {d r u : ℕ} {z : ℝ} {t : List ℕ} {x : ℝ}
    (h : Near (val d+z) t x) (hz : |z| ≤ raw r) (hr : raw r ≤ 1) (hu : |z|^3 ≤ raw u) :
    let v := run d r u t
    v.ok = true → |x - ((val v.q*z+val v.l)*z+val v.c)| ≤ raw v.e := by
  induction h with
  | empty => simp [run,val_zero,raw]
  | @push b a t y hb hy ih =>
    intro v ok
    change ((run d r u t).ok && decide (0 < v.c*v.l*v.q)) = true at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.pos_iff_ne_zero,mul_ne_zero_iff] at ok
    obtain ⟨prev,⟨hc,hl⟩,hq⟩ := ok
    rw [← Nat.pos_iff_ne_zero] at hc hl hq
    exact approx_step (d:=d) (ih prev) hb hz hr hu hc hl hq

/-- The center h is fixed point. The polynomial argument is x-val h. -/
def poly (a : J) (h : ℕ) (t : List ℕ) : J :=
  let d := minus a.c h
  let v := run d a.radius (cube a.radius) t
  a.compose v.c v.l v.q v.e (v.ok && decide (0 < d) && decide (a.radius ≤ S))

theorem Holds.poly {a : J} {p : Point} {x y : ℝ} {h : ℕ} {t : List ℕ}
    (ha : a.Holds p x) (hn : Near (x-val h) t y) :
    (a.poly h t).Holds p y := by
  apply ha.compose
  intro ok good
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨v,d⟩,r⟩ := good
  have hδ := ha.center ok
  rw [show x-val h = val (minus a.c h)+(x-val a.c) by rw [minus_val d];ring] at hn
  exact run_ok hn hδ ((raw_mono r).trans_eq raw_scale) (cube_bound hδ) v

end J

end Dyadic

end
end PackingM
