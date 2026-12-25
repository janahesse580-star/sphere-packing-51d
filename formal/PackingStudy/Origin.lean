module

public import PackingM.Matrix

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PackingStudy
noncomputable section

open PackingBase PackingM

open Mixed

namespace Origin

def block (T : Terms) := T.rows.headD []
def check (T : Terms) (p : Row → ℤ) (v : Value) :=
  integ Row.o p (block T) * v.d = v.n * T.den

structure Fixed (T : Terms) : Prop where
  d : 0 < T.den
  od : 0 < T.charge.d
  ad : 0 < T.cx.d
  bd : 0 < T.cy.d
  cd : 0 < T.cz.d
  oo : check T Row.o T.charge
  oa : check T Row.a T.cx
  ob : check T Row.b T.cy
  oc : check T Row.c T.cz
  rest : T.rows.tail.all (fun r => r.all (fun v => v.o == 0)) = true

def point (x y z : ℝ) : F := fun r => x*r.a + y*r.b + z*r.c
def aug (t x y z : ℝ) : F := fun r => t*r.o + point x y z r

def square (R : Rows) (f : F) : ℝ := innerB f f R

theorem square_pos (R : Rows) (f : F) : 0 ≤ square R f := by
  unfold square
  induction R with
  | nil => exact le_rfl
  | cons r R ih =>
    rw [innerB]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)) ih

theorem expand (R : Rows) (t x y z : ℝ) :
    square R (aug t x y z) = innerB O O R * t^2 +
      2*t*(x*innerB O X R + y*innerB O Y R + z*innerB O Z R) +
      square R (point x y z) := by
  induction R with
  | nil => simp [square,innerB]
  | cons r R ih =>
    unfold square at ih ⊢
    simp only [innerB,ih]
    simp only [aug,point,O,X,Y,Z,lift]
    ring

theorem entry {T : Terms} (h : Fixed T) {p : Row → ℤ} {v : Value} (hv : 0 < v.d)
    (hc : check T p v) : innerB O (lift p) (block T) / T.den = v.val := by
  rw [Value.val,div_eq_div_iff (Nat.cast_pos.mpr h.d).ne' (Nat.cast_pos.mpr hv).ne',O,← integ_ev]
  unfold check at hc
  exact_mod_cast hc

/-- Fix the constant angular block and the mixed entries. Only its
double-origin entry s is variable, measured after the global gain. -/
def admissible (T : Terms) (g s : ℝ) :=
  ∀ t x y z : ℝ, 0 ≤ s*t^2 + 2*g*t*(x*T.cx.val+y*T.cy.val+z*T.cz.val)
    + g*(square (block T) (point x y z) / T.den)

theorem rewrite_cost {T : Terms} (h : Fixed T) (g s t x y z : ℝ) :
    s*t^2 + 2*g*t*(x*T.cx.val+y*T.cy.val+z*T.cz.val) +
      g*(square (block T) (point x y z) / T.den) =
    (s-g*T.charge.val)*t^2 + g*(square (block T) (aug t x y z) / T.den) := by
  rw [expand,← entry h h.ad h.oa,← entry h h.bd h.ob,← entry h h.cd h.oc,
    ← entry h h.od h.oo]
  unfold O X Y Z
  ring

def kills (t x y z : ℤ) (r : Row) : Bool :=
  t*r.o+x*r.a+y*r.b+z*r.c == 0

theorem vanishes {t x y z : ℤ} {R : Rows} (h : R.all (kills t x y z) = true) :
    square R (aug t x y z) = 0 := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ht := h.1
    simp only [kills,beq_iff_eq] at ht
    have he : aug t x y z r = 0 := by
      simp only [aug,point,← add_assoc]
      exact_mod_cast ht
    unfold square
    rw [innerB,he,show innerB (aug t x y z) (aug t x y z) R = 0 from ih h.2]
    ring

theorem sharp {T : Terms} (h : Fixed T) {g : ℝ} (hg : 0 ≤ g)
    (t x y z : ℤ) (ht : t ≠ 0) (hh : (block T).all (kills t x y z) = true) :
    ∀ s : ℝ, admissible T g s ↔ g*T.charge.val ≤ s := by
  intro s
  unfold admissible
  constructor
  · intro hs
    have hq := hs t x y z
    rw [rewrite_cost h,vanishes hh,zero_div,mul_zero,add_zero] at hq
    have hp : (0:ℝ) < (t:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast ht)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hq hp)
  · intro hs a b c d
    rw [rewrite_cost h]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg _))
      (mul_nonneg hg (div_nonneg (square_pos _ _) (Nat.cast_nonneg _)))

#print axioms sharp
end Origin

end
end PackingStudy
