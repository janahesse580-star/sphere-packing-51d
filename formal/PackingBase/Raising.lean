module

public import PackingBase.Features

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Harmonic

variable {d : ℕ}

theorem op_term (a : ℝ) (i : Fin d) (x y : Vec d) (k m : ℕ) :
    op a i y (term k m x) = (a-2*k)*y i*term k m x y -
      m*x i*rad y*term k (m-1) x y := by
  rw [op_apply,diff_of_hasDerivAt (term_diff k m x y i)]
  unfold term
  cases k with
  | zero => simp; ring
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ (rad y) k]
    ring

theorem op_coord (a : ℝ) (i : Fin d) (x y : Vec d) (k m : ℕ) :
    op a i x (fun z => z i*term k m y z) =
      x i*op a i x (term k m y) - rad x*term k m y x := by
  have h : HasDerivAt (fun t => move i x t i) 1 0 := by
    simp only [move_self]
    simpa using (hasDerivAt_id' (0:ℝ)).const_add (x i)
  have h' := term_diff k m y x i
  rw [op_apply,op_apply,diff_of_hasDerivAt (h.fun_mul h'),diff_of_hasDerivAt h',move_zero]
  ring

theorem op_pair (a : ℝ) (i : Fin d) (x y : Vec d) (k m : ℕ) :
    both (op a i x) (op a i y) (term k m) =
      (a-2*k)^2*(x i*y i)*term k m x y
      - (a-2*k)*m*((y i*y i)*rad x+(x i*x i)*rad y)*term k (m-1) x y
      + m*↑(m-1 : ℕ)*(x i*y i)*rad x*rad y*term k (m-2) x y
      + m*rad x*rad y*term k (m-1) x y := by
  have h : (fun z => op a i y (term k m z)) =
      ((a-2*k)*y i) • (term k m y) -
      ((m:ℝ)*rad y) • (fun z => z i*term k (m-1) y z) := by
    ext z
    rw [op_term, term_symm k m z y, term_symm k (m-1) z y]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [both,h,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,op_coord,op_term,op_term,
    term_symm k m y x,term_symm k (m-1) y x, Nat.sub_sub,term_symm k (m-2) y x]
  ring

end Harmonic

end
end PackingBase
