module

public import PackingM.Tail
public import PackingM.Controls

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form Mixed

def scalarWeight (s : ℝ) :=
  if s ≤ 15/11 then s^192 * Real.exp (-(216*(s-1))) else 0

theorem scalar_off (s : ℝ) (hs : 15/11 < s) : scalarWeight s = 0 :=
  ite_eq_right (not_le.mpr hs)

theorem scalar_nonneg (s : ℝ) (hs : 1 ≤ s) : 0 ≤ scalarWeight s := by
  unfold scalarWeight
  have h : 0 ≤ s := by linarith
  split <;> positivity

theorem scalar_profile_le {s : ℝ} (hs : 1 ≤ s) : s^192 ≤ Real.exp (216*(s-1)) := by
  have h : s ≤ Real.exp (s-1) := by simpa using Real.add_one_le_exp (s-1)
  apply (pow_le_pow_left₀ (by linarith : 0 ≤ s) h 192).trans
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

theorem Shape.scalar_order (A : Shape) (hw : A.W = scalarWeight)
    (hu : A.U = fun _ => 0) (ho : A.T.phi.Controls)
    (hi : A.Interior (15/11)) : A.Ordered := by
  apply A.ordered hi
  · rw [hw]; exact scalar_nonneg
  · rw [hw]; exact scalar_off
  intro a b t ha hab hb hs he
  rw [hu]
  exact A.T.phi.nonpos ho hs he le_rfl zero_le_one le_rfl zero_le_one

namespace Input

theorem from_envelope {l m J A y z : ℝ} {E F G : ℝ}
    (hl : 0 ≤ l) (hml : m ≤ l)
    (hj : 0 ≤ J) (hj' : J ≤ Real.exp y)
    (he : 0 ≤ E) (he' : E ≤ Real.exp 22) (hf : F ≤ Real.exp y)
    (hg : (1-epsilon)*Real.exp z ≤ G)
    (h : A * G ≤ (1-epsilon)*E*(J*(l*F-m*J))) :
    A * Real.exp z ≤ Real.exp 22 * (J*(l*Real.exp y-m*J)) := by
  have hp := sub_pos.mpr epsilon_small
  have hn : 0 ≤ J*(l*Real.exp y-m*J) :=
    mul_nonneg hj (sub_nonneg.mpr (mul_le_mul hml hj' hj hl))
  rcases le_total A 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (Real.exp_pos _).le).trans
      (mul_nonneg (Real.exp_pos _).le hn)
  apply le_of_mul_le_mul_left _ hp
  calc
    (1-epsilon)*(A*Real.exp z) = A*((1-epsilon)*Real.exp z) := by ring
    _ ≤ A * G := mul_le_mul_of_nonneg_left hg ha
    _ ≤ _ := h
    _ ≤ (1-epsilon)*E*(J*(l*Real.exp y-m*J)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hf hl) le_rfl) hj)
        (mul_nonneg hp.le he)
    _ ≤ (1-epsilon)*Real.exp 22*(J*(l*Real.exp y-m*J)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' hp.le) hn
    _ = _ := by ring

theorem from_transformed {l m J A y z x : ℝ}
    (hz : x + z = 22+2*y)
    (h : A * Real.exp z ≤ Real.exp 22 * (J*(l*Real.exp y-m*J))) :
    A ≤ Real.exp x * (l * (J * Real.exp (-y)) - m * (J * Real.exp (-y))^2) := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos z)
  refine h.trans_eq ?_
  have hy : Real.exp x * Real.exp z = Real.exp 22 * Real.exp y ^ 2 := by
    rw [← Real.exp_add,hz,Real.exp_add,two_mul,Real.exp_add,sq]
  rw [mul_right_comm (Real.exp x),hy,Real.exp_neg]
  have hp := Real.exp_pos y
  field_simp

end Input

end
end PackingM
