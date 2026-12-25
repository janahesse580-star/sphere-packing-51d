module

public import PackingBase.Gram

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace Harmonic

abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def ip (x y : Vec d) := ∑ i, x i * y i
def rad (x : Vec d) := ip x x
def move (i : Fin d) (x : Vec d) (t : ℝ) : Vec d :=
  fun j => x j + if j=i then t else 0

theorem move_self (i : Fin d) (x : Vec d) (t : ℝ) : move i x t i = x i + t := by
  simp [move]

@[simp] theorem move_zero (i : Fin d) (x : Vec d) : move i x 0 = x := by
  ext
  simp [move]

theorem ip_symm (x y : Vec d) : ip x y = ip y x := by
  simp only [ip,mul_comm]

theorem ip_move (x y : Vec d) (i : Fin d) (t : ℝ) :
    ip x (move i y t) = ip x y + x i * t := by
  simp [ip, move, mul_add, Finset.sum_add_distrib, mul_ite]

theorem rad_move (y : Vec d) (i : Fin d) (t : ℝ) :
    rad (move i y t) = rad y + 2*y i*t + t^2 := by
  unfold rad
  rw [ip_move, ip_symm (move i y t) y,ip_move,move_self]
  ring

/-- Apply a times multiplication by the i-th coordinate minus the
squared norm times differentiation in that coordinate. -/
def op (a : ℝ) (i : Fin d) (x : Vec d) : (Vec d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := a*x i*f x - rad x * diff (fun t => f (move i x t))
  map_add' f g := by
    change a*x i*(f x+g x) - rad x *
      diff ((fun t => f (move i x t)) + fun t => g (move i x t)) = _
    rw [map_add]
    ring
  map_smul' c f := by
    change a*x i*(c*f x) - rad x * diff (c • fun t => f (move i x t)) = _
    rw [map_smul]
    simp only [RingHom.id_apply,smul_eq_mul]
    ring

theorem op_apply (a : ℝ) (i : Fin d) (x : Vec d) (f : Vec d → ℝ) :
    op a i x f = a*x i*f x - rad x * diff (fun t => f (move i x t)) := rfl

def term (k m : ℕ) (x y : Vec d) := rad x ^ k * rad y ^ k * ip x y ^ m

theorem term_symm (k m : ℕ) (x y : Vec d) : term k m x y = term k m y x := by
  unfold term
  rw [ip_symm,mul_comm (rad x ^ k)]

theorem term_diff (k m : ℕ) (x y : Vec d) (i : Fin d) :
    HasDerivAt (fun t => term k m x (move i y t))
      (rad x^k * (k * rad y^(k-1) * (2*y i)) * ip x y^m +
        rad x^k * rad y^k * (m * ip x y^(m-1) * x i)) 0 := by
  have hRAD : HasDerivAt (fun t => rad (move i y t)) (2*y i) 0 := by
    simp only [rad_move]
    have H := ((hasDerivAt_const (0:ℝ) (rad y)).fun_add
      ((hasDerivAt_id' (0:ℝ)).const_mul (2*y i))).fun_add ((hasDerivAt_id' (0:ℝ)).fun_pow 2)
    simpa using H
  have hIP : HasDerivAt (fun t => ip x (move i y t)) (x i) 0 := by
    simp only [ip_move]
    simpa using (hasDerivAt_const (0:ℝ) (ip x y)).fun_add ((hasDerivAt_id' (0:ℝ)).const_mul (x i))
  simpa only [move_zero,term] using ((hRAD.fun_pow k).const_mul (rad x^k)).fun_mul (hIP.fun_pow m)

end Harmonic

end
end PackingBase
