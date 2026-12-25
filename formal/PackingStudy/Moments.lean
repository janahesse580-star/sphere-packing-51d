module

public import PackingM.Endpoints

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

namespace Legacy

open Form

/-- Coefficient comparison with two (positive) common denominators. -/
def dominates (m n : ℕ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x*n ≤ y*m) && dominates m n xs ys
  | _,_ => false

theorem order {m n : ℕ} {a b : List ℤ} (hm : 0 < m) (hn : 0 < n)
    (h : dominates m n a b = true) (x : ℝ) (hx : 0 ≤ x) :
    horner x a / m ≤ horner x b / n := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)]
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [horner]
    | cons => simp [dominates] at h
  | cons z a ih =>
    cases b with
    | nil => simp [dominates] at h
    | cons u b =>
      simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [horner,horner,add_mul,add_mul,mul_assoc,mul_assoc]
      exact add_le_add (by exact_mod_cast h.1) (mul_le_mul_of_nonneg_left (ih h.2) hx)

theorem lower_nonneg {m n : ℕ} {a b : List ℤ} (hm : 0 < m) (hn : 0 < n)
    (h : dominates m n a b = true) (hu : OnRay ((poly var a).frac m))
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ horner x b / n := by
  have h0 := hu x hx
  rw [eval,eval_poly,eval] at h0
  exact h0.trans (order hm hn h x hx)

/-- Factors are written with integer coefficients, after clearing
denominators. A zero imaginary part permits a double root. -/
inductive Factor where
  | single (a b : ℕ)
  | pair (a : ℤ) (b c : ℕ)

def Factor.code : Factor → Form
  | single a b => (Form.num a).add ((Form.num b).mul var)
  | pair a b c => ((((Form.num b).mul var).add (Form.num a).neg).pow 2).add ((Form.num c).pow 2)

def product : List Factor → Form
  | [] => Form.num 1
  | f::t => f.code.mul (product t)

theorem product_pos (a : List Factor) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ eval x (product a) := by
  induction a with
  | nil => simp [product,eval]
  | cons f t ih =>
    rw [product,eval]
    apply mul_nonneg _ ih
    cases f with
    | single u v =>
      simp only [Factor.code,eval,Int.cast_natCast]
      positivity
    | pair u v w =>
      rw [Factor.code,eval,eval,eval]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem product_nonneg {L n : ℕ} {q : PosRat} {b : List ℤ} {f : List Factor}
    (h : Verified L (poly var b) (q.form.mul (product f)) = true)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ horner x b / n := by
  have hh := identity h x
  rw [eval_poly,eval,eval,q.ev] at hh
  rw [hh]
  exact div_nonneg (mul_nonneg q.pos.le (product_pos f x hx)) (Nat.cast_nonneg _)

/-- Unnormalized sum of monomial coefficients times (d/2)_j. -/
def moment (d : ℕ) : List ℤ → ℝ
  | [] => 0
  | t::v => t + ((d:ℝ)/2)*moment (d+2) v

def momentZ (d : ℕ) : List ℤ → ℤ
  | [] => 0
  | t::v => t*2^(v.length+1) + (d:ℤ)*momentZ (d+2) v

theorem moment_eq (d : ℕ) (u : List ℤ) :
    (momentZ d u : ℝ) = moment d u * 2^u.length := by
  induction u generalizing d with
  | nil => simp [momentZ,moment]
  | cons t v ih =>
    rw [momentZ,moment,List.length_cons,Int.cast_add,Int.cast_mul,Int.cast_mul,ih]
    push_cast
    rw [pow_succ]
    ring

theorem moment_cert {d m : ℕ} {q : PosRat} {a : List ℤ} (hm : 0 < m)
    (h : momentZ d a * q.d = (q.n:ℤ) * m * 2^a.length) :
    moment d a / m = q.val := by
  have he := congrArg (Int.cast (R:=ℝ)) h
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,moment_eq] at he
  rw [PosRat.val,div_eq_div_iff (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr q.ok.2).ne']
  rw [mul_right_comm] at he
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^a.length ≠ 0) he

theorem origin_cert {m : ℕ} {a : List ℤ} {q : PosRat} (hm : 0 < m)
    (h : a.headD 0 * q.d = (q.n:ℤ)*m) : horner 0 a / m = q.val := by
  have he : horner 0 a = (a.headD 0:ℝ) := by cases a <;> simp [horner,List.headD]
  rw [he,PosRat.val,div_eq_div_iff (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr q.ok.2).ne']
  exact_mod_cast h

end Legacy

end
end PackingStudy
