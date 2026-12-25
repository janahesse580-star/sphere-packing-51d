module

public import PackingM.Shape

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Harmonic Mixed
open scoped RealInnerProductSpace

variable {d : ℕ}
local notation "E" => Space d
def direction (x : E) : Vec d := fun i => x i / ‖x‖

theorem direction_ip (x y : E) : ip (direction x) (direction y) =
    ⟪x,y⟫ / (‖x‖ * ‖y‖) := by
  simp only [ip,direction,div_mul_div_comm,← Finset.sum_div,PiLp.inner_apply,Real.inner_apply]

theorem direction_rad {x : E} (h : x ≠ 0) : rad (direction x) = 1 := by
  rw [rad,direction_ip,real_inner_self_eq_norm_sq,sq,div_self]
  exact mul_ne_zero (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr h)

theorem direction_cos (x y : E) : ip (direction x) (direction y) =
    cosv ‖x-y‖ ‖x‖ ‖y‖ := by
  rw [direction_ip,cosv,norm_sub_sq_real]
  ring

theorem cos_bound {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    -1 ≤ cosv ‖x-y‖ ‖x‖ ‖y‖ := by
  rw [← direction_cos,direction_ip,
      le_div_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)), neg_one_mul]
  exact neg_le_of_abs_le (abs_real_inner_le_norm x y)


def axis (hd : 0 < d) : Vec d := fun i => if i = ⟨0,hd⟩ then 1 else 0
def unit (hd : 0 < d) (x : E) : Vec d := if x = 0 then axis hd else direction x

theorem unit_rad (hd : 0 < d) (x : E) : rad (unit hd x) = 1 := by
  by_cases h : x = 0
  · simp [unit,h,axis,rad,ip]
  · simpa [unit,h] using direction_rad h

theorem cosine_norm (x y z : E) : cosine (‖x‖^2) (‖y‖^2) (‖z‖^2) =
    cosv ‖z‖ ‖x‖ ‖y‖ := by
  rw [cosine,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),cosv]

namespace Shape

variable (A : Shape) (g : ℝ) (hd : 0 < d)

def vec (x : E) := if x = 0 then O else vector (A.W (‖x‖^2)) (A.U (‖x‖^2))

def K (x y : E) : ℝ :=
  g * A.T.signal d (ip (unit hd x) (unit hd y)) (A.vec x) (A.vec y)

theorem gram_K (hg : 0 ≤ g) : Gram (A.K g hd) := by
  have h := (Mixed.gram 0 (unit hd) A.vec (unit_rad hd) A.T.rows).scale
    (div_nonneg hg (Nat.cast_nonneg (α := ℝ) A.T.den))
  unfold K Terms.signal
  simp only [div_mul_eq_mul_div,mul_div_assoc] at h
  exact h

theorem K_symm (x y : E) : A.K g hd x y = A.K g hd y x := by
  have he : ip (unit hd x) (unit hd y) = ip (unit hd y) (unit hd x) := by
    unfold ip
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [K,K,he,Terms.transposed]

variable (h : Terms.Checked d A.T)
include h

theorem K_00 : A.K g hd 0 0 = g * A.T.charge.val := by
  simp only [K,vec,ite_true,h.at_zero]

theorem K_0x {x : E} (hx : x ≠ 0) :
    A.K g hd 0 x = g * (A.W (‖x‖^2) * A.T.origin (A.U (‖x‖^2))) := by
  simp only [K,vec,hx,ite_true,ite_false,h.at_one]

theorem K_xy {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.K g hd x y = g * (A.W (‖x‖^2) * A.W (‖y‖^2) *
      A.T.phi.val (ip (direction x) (direction y)) (A.U (‖x‖^2)) (A.U (‖y‖^2))) := by
  simp only [K,vec,unit,hx,hy,ite_false,h.both]

theorem K_corner {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.K g hd x y = g * A.corner (‖x‖^2) (‖y‖^2) (‖x-y‖^2) := by
  rw [A.K_xy g hd h hx hy,direction_cos,corner,cosine_norm]

theorem K_diag {x : E} (hx : x ≠ 0) :
    A.K g hd x x + A.K g hd x 0 + A.K g hd 0 x = g * A.diag (‖x‖^2) := by
  rw [A.K_symm g hd x 0,A.K_0x g hd h hx,A.K_xy g hd h hx hx,
      show ip (direction x) (direction x) = 1 from direction_rad hx,diag]
  ring

theorem K_cutoff (hw : ∀ s, 4 ≤ s → A.W s = 0) {x : E} (hx : 2 ≤ ‖x‖)
    (y : E) : A.K g hd x y = 0 := by
  have px : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have he := hw (‖x‖^2) (by nlinarith only [hx])
  by_cases hy : y = 0
  · rw [hy,A.K_symm,A.K_0x g hd h px,he,zero_mul,mul_zero]
  rw [A.K_xy g hd h px hy,he,zero_mul,zero_mul,mul_zero]
end Shape

end
end PackingM
