module

public import PackingBase.Raising

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Harmonic

variable {d : ℕ}

def raiseK (a : ℝ) (K : Vec d → Vec d → ℝ) (x y : Vec d) :=
  ∑ i, both (op a i x) (op a i y) K

theorem Gram.raiseK {K : Vec d → Vec d → ℝ} (h : Gram K) (a : ℝ) :
    Gram (Harmonic.raiseK a K) := h.lift (op a)

theorem raiseK_add (a : ℝ) (K H : Vec d → Vec d → ℝ) :
    raiseK a (fun x y => K x y + H x y) = fun x y => raiseK a K x y + raiseK a H x y := by
  ext x y
  simp only [raiseK,both_add,Finset.sum_add_distrib]

theorem raiseK_mul (a b : ℝ) (K : Vec d → Vec d → ℝ) :
    raiseK a (fun x y => b*K x y) = fun x y => b * raiseK a K x y := by
  ext x y
  simp only [raiseK,both_mul,Finset.mul_sum]

theorem raiseK_zero (a : ℝ) :
    raiseK a (fun _ _ : Vec d => 0) = fun _ _ => 0 := by
  simpa using raiseK_mul a 0 (fun _ _ : Vec d => 0)

theorem raiseK_collect (a : ℝ) (x y : Vec d) (k m : ℕ) :
    raiseK a (term k m) x y =
      (a-2*k)^2*ip x y*term k m x y
      - (a-2*k)*m*(rad y*rad x+rad x*rad y)*term k (m-1) x y
      + m*↑(m-1 : ℕ)*ip x y*rad x*rad y*term k (m-2) x y
      + d*(m*rad x*rad y*term k (m-1) x y) := by
  simp only [raiseK,op_pair,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rad,ip]
  ring

theorem power_lower (m : ℕ) (t : ℝ) :
    (m:ℝ) * ↑(m-1 : ℕ) * t * t^(m-2) = m*((m:ℝ)-1)*t^(m-1) := by
  match m with
  | 0 => norm_num
  | 1 => norm_num
  | n+2 =>
    rw [Nat.add_sub_cancel,show n+2-1=n+1 by omega,pow_succ]
    push_cast
    ring

/-- A homogeneous monomial gives just two monomials in the next degree.
This includes m=0 and m=1, where natural subtraction truncates. -/
theorem raiseK_term (a : ℝ) (x y : Vec d) (k m : ℕ) :
    raiseK a (term k m) x y =
      (a-2*k)^2 * term k (m+1) x y +
      m*(4*k+(m:ℝ)-1+d-2*a) * term (k+1) (m-1) x y := by
  rw [raiseK_collect]
  unfold term
  rw [pow_succ (ip x y) m,pow_succ (rad x) k,pow_succ (rad y) k]
  linear_combination (rad x * rad y * rad x^k * rad y^k) * power_lower m (ip x y)

end Harmonic

end
end PackingBase
