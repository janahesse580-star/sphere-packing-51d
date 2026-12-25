module

public import PackingM.Kernel

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Harmonic Mixed
namespace Shape
variable {d : ℕ} (A : Shape) (g : ℝ) (hd : 0 < d)
local notation "E" => Space d

theorem K_triangle (h : Terms.Checked d A.T) (hg : 0 ≤ g) (H : A.Ordered)
    {u v : E} (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) (hw : 1 ≤ ‖u-v‖) :
    A.K g hd u v + A.K g hd (v-u) (-u) + A.K g hd (-v) (u-v) ≤ 0 := by
  have pu : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have pv : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have pw : u-v ≠ 0 := norm_pos_iff.mp (by linarith)
  have pn : v-u ≠ 0 := by rw [← neg_sub u v]; exact neg_ne_zero.mpr pw
  have h1 := cos_bound pu pv
  have h2 := cos_bound (neg_ne_zero.mpr pv) pw
  have h3 := cos_bound pn (neg_ne_zero.mpr pu)
  have e1 : -v - (u-v) = -u := by abel
  have e2 : v-u - -u = v := by abel
  rw [e1,norm_neg,norm_neg] at h2
  rw [e2,norm_neg,norm_sub_rev v u] at h3
  have ht := A.apply_ordered (‖u‖^2) (‖v‖^2) (‖u-v‖^2) H
    (by nlinarith only [hu]) (by nlinarith only [hv]) (by nlinarith only [hw])
    (by rw [cosine_norm]; exact h1) (by rw [cosine_norm]; exact h3)
    (by rw [cosine_norm]; exact h2)
  rw [A.K_corner g hd h pu pv, A.K_corner g hd h pn (neg_ne_zero.mpr pu),
      A.K_corner g hd h (neg_ne_zero.mpr pv) pw, e1,e2,norm_neg,norm_neg,norm_sub_rev v u,
      ← mul_add,← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos hg ht

end Shape

end
end PackingM
