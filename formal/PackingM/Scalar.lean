module

public import PackingM.RadialScale

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form Mixed
namespace Input

def JJ := ((Form.num 1).add (((Form.num 4).frac 11).mul var)).pow 192
def Y := ((Form.num 864).frac 11).mul var
def Z := ((Form.num 1640).frac 11).mul var

variable (D : Input) (l m : PosRat)

def scalarGoal :=
  let e := (Form.num 1).add epsF.neg
  let j := JJ.mul ((l.form.mul (expAux Y 0 181)).add (m.form.mul JJ).neg)
  let t := D.aF ((Form.num 22).add ((Form.num 8).mul var))
  (((e.mul (expAux (Form.num 22) 0 164)).mul j)).add
    (t.mul (expAux Z 0 270)).neg

theorem scalar_unit (hc : OnInterval (D.scalarGoal l m)) (hlm : m.val ≤ l.val)
    (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    D.A (22+8*v) ≤ Real.exp (22+8*v) *
      (l.val*scalarWeight (1+4/11*v) - m.val*scalarWeight (1+4/11*v)^2) := by
  have hu : 1 ≤ 1+4/11*v := by linarith
  have he : 1+4/11*v ≤ 15/11 := by linarith
  have hy : eval v Y = 864/11*v := by simp [Y,eval]
  have hz : eval v Z = 1640/11*v := by simp [Z,eval]
  have hj : eval v JJ = (1+4/11*v)^192 := by simp [JJ,eval]
  have h22 : eval v (Form.num 22) = 22 := by simp [eval]
  have h0 := expAux_bounds (s:=Form.num 22) (x:=v) (by rw [h22]; norm_num) 164
  have h1 := expAux_bounds (s:=Y) (x:=v) (by rw [hy]; positivity) 181
  have h2 := relative_exp (t:=Z) (v:=v) (by rw [hz]; positivity) (by rw [hz]; linarith)
  rw [h22] at h0
  rw [hy] at h1
  rw [hz] at h2
  have hr := hc v hv hv1
  simp only [scalarGoal,eval,eps_eval,a_ev,hj,PosRat.ev,Int.cast_one,Int.cast_ofNat,
    ← sub_eq_add_neg,sub_nonneg] at hr
  have hp := scalar_profile_le hu
  rw [show 216*(1+4/11*v-1)=864/11*v by ring] at hp
  rw [scalarWeight,ite_eq_left he,show 216*(1+4/11*v-1)=864/11*v by ring]
  exact from_transformed (z := 1640/11*v) (by ring)
    (from_envelope l.pos.le hlm (by positivity) hp h0.1 h0.2 h1.2 h2 hr)

theorem scalar_value (ha : D.a = 22) (he : D.R = 15/11)
    (hw : D.ang.W = scalarWeight) (hu : D.ang.U = fun _ => 0)
    (hl : -2*D.g.val*D.ang.T.cx.val = l.val)
    (hm : D.g.val * D.ang.T.phi.xx.val 1 = m.val)
    (hlm : m.val ≤ l.val)
    (hc : OnInterval (D.scalarGoal l m)) : D.Diagonal := by
  intro s hs hs'
  rw [he] at hs'
  have h := D.scalar_unit l m hc hlm ((s-1)*11/4) (by linarith) (by linarith)
  rw [show 1+4/11*((s-1)*11/4)=s by ring,show 22+8*((s-1)*11/4)=22*s by ring] at h
  rw [ha,Nat.cast_ofNat]
  refine h.trans_eq ?_
  simp only [Shape.diag,hw,hu,Terms.origin,Six.val,← hl,← hm]
  ring

theorem linear_eq {L : ℕ} (h : Verified L
    (((Form.num (-2)).mul D.g.form).mul D.ang.T.cx.form) l.form = true) :
    -2*D.g.val*D.ang.T.cx.val = l.val := by
  simpa only [eval,Value.ev,PosRat.ev,Int.cast_neg,Int.cast_ofNat] using identity h 0

theorem quadratic_eq {L : ℕ} (h : Verified L
    (D.g.form.mul (D.ang.T.phi.xx.form (Form.num 1))) m.form = true) :
    D.g.val*D.ang.T.phi.xx.val 1 = m.val := by
  simpa only [eval,Value.ev,PosRat.ev,Poly.ev,Int.cast_one] using identity h 0
end Input

end
end PackingM
