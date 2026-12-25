module

public import PackingBase.Form

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Form

theorem hom_nonnegative (a b : Form) (x : ℝ) (ha : 0 ≤ eval x a) (hb : 0 ≤ eval x b)
    (w : List ℕ) : 0 ≤ eval x (hom a b (w.map Int.ofNat)) := by
  induction w with
  | nil => simp [hom,eval]
  | cons c t ih =>
    rw [List.map_cons,hom,eval,eval,eval,eval,eval]
    exact add_nonneg (mul_nonneg (by simp) (pow_nonneg hb _)) (mul_nonneg ha ih)

end Form

/-- Witness for a positive multiple of two squares with nonnegative
monomial weights plus a homogeneous polynomial with natural coefficients. -/
structure SquareCert where
  num : ℕ
  den : ℕ
  parity : ℕ
  u : List ℤ
  v : List ℤ
  rem : List ℕ

namespace SquareCert
open Form

def rhs (c : SquareCert) (b : Form) : Form :=
  let m := (pow b c.parity).mul ((hom var b c.u).pow 2)
  let n := (var.mul (pow b (1-c.parity))).mul ((hom var b c.v).pow 2)
  let r := hom var b (c.rem.map Int.ofNat)
  (((m.add n).add r).mul (Form.num c.num)).frac c.den

theorem rhs_nonnegative (c : SquareCert) (b : Form) (x : ℝ)
    (hx : 0 ≤ x) (hb : 0 ≤ eval x b) : 0 ≤ eval x (c.rhs b) := by
  simp only [rhs, eval, Int.cast_natCast]
  have he := hom_nonnegative var b x hx hb c.rem
  exact div_nonneg (mul_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pow_nonneg hb _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hx (pow_nonneg hb _)) (sq_nonneg _))) he)
    (by positivity)) (by positivity)

theorem valid {c : SquareCert} {n : ℕ} {a b : Form}
    (h : Verified n a (c.rhs b) = true)
    (x : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ eval x b) : 0 ≤ eval x a := by
  rw [identity h]
  exact rhs_nonnegative c b x hx hb

def complement := Form.add (Form.num 1) (neg var)

theorem interval {c : SquareCert} {n : ℕ} {a : Form}
    (h : Verified n a (c.rhs complement) = true)
    (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ eval x a :=
  valid h x hx (by simp only [complement,eval,Int.cast_one]; linarith)

theorem ray {c : SquareCert} {n : ℕ} {a : Form}
    (h : Verified n a (c.rhs (Form.num 1)) = true)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ eval x a :=
  valid h x hx (by simp [eval])

end SquareCert

end
end PackingBase
