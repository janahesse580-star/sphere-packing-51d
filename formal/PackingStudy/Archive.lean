module

public import PackingStudy.Priced
public import PackingStudy.Outside
public import PackingStudy.Moments

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

namespace Legacy
open Annulus

/-- Original scalar pair, upper rounding and possibly recentered
matrix kernel. Only the origin charge may change in this replacement. -/
structure Archive where
  source : ℕ
  ref : Input
  rows : Mixed.Terms
  m : ℕ
  a : List ℤ
  b : List ℤ
  w : List ℤ
  P₀ : PosRat
  J : PosRat
  S : PosRat
  E : PosRat

namespace Archive
variable (V : Archive)

def A := fun x => horner x V.a / V.m
def B := fun x => horner x V.b / V.m
def ang : Shape := ⟨V.rows,V.ref.ang.W,V.ref.ang.U⟩
def price := ((V.P₀.add V.S).add V.E).div V.J

def K {n : ℕ} (hn : 0 < n) := V.ang.K V.ref.g.val hn

structure Valid (n : ℕ) (V : Archive) : Prop where
  positive : 0 < n
  allowed : n ≤ V.source
  gain : 0 < V.ref.g.val
  matrix : Mixed.Terms.Checked n V.rows
  diagonal : ∀ u, V.ang.diag u = V.ref.ang.diag u
  zero : V.ref.g.val * V.rows.charge.val = V.S.val
  sorted : V.ang.Ordered
  off : ∀ u, 4 ≤ u → V.ref.ang.W u = 0
  coverage : Covered V.source V.ref.a (Annulus.residual V.ref) V.ref.a V.E.val
  upper : ∀ x, 0 ≤ x → V.A x ≤ V.ref.A x
  sign : ∀ x, 0 ≤ x → 0 ≤ V.B x
  a0 : V.A 0 = V.P₀.val
  b0 : V.B 0 = V.J.val
  ca : chain 0 2 V.w = V.a
  cb : chain n (-2) V.w = V.b

namespace Valid
variable {n : ℕ} {V : Archive} (h : Valid n V)
include h

theorem charge : V.K h.positive 0 0 = V.S.val := by
  rw [K,V.ang.K_00 _ _ h.matrix]
  exact h.zero

theorem cutoff {x : Space n} (hx : 2 ≤ ‖x‖) (y : Space n) : V.K h.positive x y = 0 :=
  V.ang.K_cutoff _ _ h.matrix h.off hx y

theorem compare (x : Space n) (hx : 1 ≤ ‖x‖) :
    Real.exp (-(V.ref.a*‖x‖^2)) * V.A (V.ref.a*‖x‖^2) +
      (V.K h.positive x x + V.K h.positive x 0 + V.K h.positive 0 x) ≤
      Annulus.residual V.ref (V.ref.a*‖x‖^2) := by
  have ha : (V.ref.a:ℝ) ≠ 0 := (Nat.cast_pos.mpr V.ref.a_pos).ne'
  have hx' : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  unfold K Annulus.residual
  rw [V.ang.K_diag _ _ h.matrix hx',h.diagonal,mul_div_cancel_left₀ _ ha]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h.upper _ (by positivity)) (Real.exp_pos _).le) _

theorem summed {I : Type} (s : Finset I) (z : I → Space n)
    (hz : ∀ i ∈ s, 1 ≤ ‖z i‖) (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ ‖z i - z j‖) :
    ∑ i ∈ s, (Real.exp (-(V.ref.a*‖z i‖^2)) * V.A (V.ref.a*‖z i‖^2) +
       (V.K h.positive (z i) (z i) + V.K h.positive (z i) 0 + V.K h.positive 0 (z i))) ≤
         V.E.val := by
  refine (Finset.sum_le_sum fun i hi => h.compare (z i) (hz i hi)).trans ?_
  apply h.coverage.total h.positive h.allowed s z hz hp
  intro i hi
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith only [hz i hi])

theorem exterior (x : Space n) (hx : 4 ≤ ‖x‖) :
    Real.exp (-(V.ref.a*‖x‖^2)) * V.A (V.ref.a*‖x‖^2) ≤ 0 := by
  have ha : 0 < (V.ref.a:ℝ) := Nat.cast_pos.mpr V.ref.a_pos
  have hs : 16 ≤ ‖x‖^2 := by nlinarith only [hx]
  have hc := h.compare x (by linarith)
  have ht : V.K h.positive 0 x = 0 := by
    rw [K,V.ang.K_symm]; exact h.cutoff (by linarith) _
  rw [ht,h.cutoff (show 2 ≤ ‖x‖ by linarith),h.cutoff (show 2 ≤ ‖x‖ by linarith),
    zero_add,zero_add,add_zero] at hc
  exact hc.trans (h.coverage.beyond _ (le_mul_of_one_le_right ha.le (by linarith))
    (by rw [mul_comm (16:ℝ)]; exact mul_le_mul_of_nonneg_left hs ha.le))

def cert : Budget.Certificate n where
  dim_pos := h.positive
  K := V.K h.positive
  a := V.ref.a
  A := V.A
  B := V.B
  weights := V.w
  den := V.m
  a_ge := V.ref.a_ge
  gram := V.ang.gram_K _ _ h.gain.le
  K_triangle := V.ang.K_triangle _ _ h.matrix h.gain.le h.sorted
  K_cutoff := h.cutoff
  allowance := V.E.val
  paid := V.E.pos.le
  correction := h.summed
  exterior := h.exterior
  charge_pos := by rw [h.charge]; exact V.S.pos.le
  freq_pos := h.sign
  a_zero_pos := by rw [h.a0]; exact V.P₀.pos
  b_zero_pos := by rw [h.b0]; exact V.J.pos
  expandA := fun x => by rw [h.ca,A]
  expandB := fun x => by rw [h.cb,B]

theorem ratio : h.cert.ratio = V.price.val := by
  change (V.A 0 + V.K h.positive 0 0 + V.E.val)/V.B 0 = _
  rw [price,PosRat.value_div,PosRat.value_add,PosRat.value_add,h.a0,h.b0,h.charge]

end Valid
end Archive
end Legacy

end
end PackingStudy
