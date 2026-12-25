module

public import PackingM.Input

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form
namespace Input

structure Basic (d : ℕ) (P : Input) : Prop where
  dimension : 0 < d
  gain : 0 < P.g.val
  matrices : Mixed.Terms.Checked d P.ang.T
  space : OnRay P.spaceGoal
  freq : OnRay P.freqGoal
  a : Verified (2^4096) (P.aF (Form.num 0)) P.A₀.form = true
  b : Verified (2^4096) (P.bF (Form.num 0)) P.B₀.form = true
  charge : Verified (2^4096) (P.g.form.mul P.ang.T.charge.form) P.S₀.form = true
  chainA : chain 0 2 P.weights = P.ac
  chainB : chain d (-2) P.weights = P.bc
  diag : P.Diagonal
  extent : P.R < 4
  vanish : ∀ s, P.R < s → P.ang.W s = 0

structure Checks (d : ℕ) (P : Input) : Prop extends Basic d P where
  ordered : P.ang.Ordered

namespace Checks
variable {D : Input} {d : ℕ} (h : Checks d D)
include h

theorem a_zero : D.A 0 = D.A₀.val := by
  simpa only [a_ev,eval,Int.cast_zero,PosRat.ev] using identity h.a 0

theorem b_zero : D.B 0 = D.B₀.val := by
  simpa only [b_ev,eval,Int.cast_zero,PosRat.ev] using identity h.b 0


theorem charge_eq : D.g.val * D.ang.T.charge.val = D.S₀.val := by
  simpa only [eval,Mixed.Value.ev,PosRat.ev] using identity h.charge 0

theorem at_origin : D.ang.K D.g.val h.dimension 0 0 = D.S₀.val := by
  rw [D.ang.K_00 _ _ h.matrices,h.charge_eq]

def cert : Certificate d where
  dim_pos := h.dimension
  a := D.a
  K := D.ang.K D.g.val h.dimension
  A := D.A
  B := D.B
  weights := D.weights
  den := D.den
  a_ge := D.a_ge
  gram := D.ang.gram_K _ _ h.gain.le
  K_triangle := D.ang.K_triangle _ _ h.matrices h.gain.le h.ordered
  K_cutoff := D.ang.K_cutoff _ _ h.matrices (fun s hs => h.vanish s (h.extent.trans_le hs))
  diagonal := by
    intro x hx
    rw [D.ang.K_diag _ _ h.matrices (norm_pos_iff.mp (by linarith : 0 < ‖x‖))]
    exact D.radial_diag h.diag h.space h.vanish _ (by nlinarith only [hx])
  charge_pos := h.at_origin.symm ▸ D.S₀.pos.le
  freq_pos := D.freq_pos h.freq
  a_zero_pos := h.a_zero.symm ▸ D.A₀.pos
  b_zero_pos := h.b_zero.symm ▸ D.B₀.pos
  expandA := fun x => by rw [h.chainA,A]
  expandB := fun x => by rw [h.chainB,B]

end Checks
end Input

end
end PackingM
