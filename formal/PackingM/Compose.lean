module

public import PackingM.Upper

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
variable {a : J} {p : Point} {x : ℝ}

def off (a : J) := {a with c := B}

theorem Holds.off (ha : a.Holds p x) : a.off.Holds p (x-val a.c) := by
  intro ok
  have h := ha ok
  have he : a.off.real.value p = a.real.value p - val a.c := by
    simp only [J.off,real,Q.value,Q.line,Q.quad,val_zero]
    ring
  rw [he,sub_sub_sub_cancel_right]
  exact h

/-- Evaluate a centered quadratic and inflate by an independently checked local error. -/
def compose (a : J) (c l q e : ℕ) (valid : Bool) :=
  (((((number q).mul a.off).add (number l)).mul a.off).add (number c)).inflate e
    (a.ok && valid)

theorem Holds.compose {c l q e : ℕ} {valid : Bool} {y : ℝ} (ha : a.Holds p x)
    (h : a.ok = true → valid = true →
      |y - ((val q * (x-val a.c) + val l)*(x-val a.c) + val c)| ≤ raw e) :
    (a.compose c l q e valid).Holds p y := by
  apply (((((const_ok q).mul ha.off).add (const_ok l)).mul ha.off).add (const_ok c)).inflate
  intro good _
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp good
  exact h ha hb

def cube (r : ℕ) := r ⊠ r ⊠ r ⊘ (S ⊠ S) ⊞ 1

theorem approx_quad {d x c c' l l' q q' ec el eq r : ℝ}
    (hx : |x - ((q*d+l)*d+c)| ≤ r)
    (hd : |d| ≤ 1) (hc : |c-c'| ≤ ec) (hl : |l-l'| ≤ el) (hq : |q-q'| ≤ eq) :
    |x - ((q'*d+l')*d+c')| ≤ r + (eq+el+ec) := by
  have h := band hx (band (once (band (once hq hd) hl) hd) hc)
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

theorem cube_bound {d : ℝ} {n : ℕ} (h : |d| ≤ raw n) : |d|^3 ≤ raw (cube n) :=
  (pow_le_pow_left₀ (abs_nonneg d) h 3).trans (ceil_cube n)

end J

end Dyadic

end
end PackingM
