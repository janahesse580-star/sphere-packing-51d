module

public import PackingM.Exponential
public import PackingM.Controls

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form Mixed
namespace Shape

theorem profile_bound {R s : ℝ} (p : ℕ) (hr : 1 < R) (hs : 1 ≤ s) (hx : s ≤ R) :
    profile R p s ≤ 1 := by
  rw [profile_active _ hx]
  exact pow_le_one₀ (div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hr.le))
    ((div_le_one (sub_pos.mpr hr)).mpr (by linarith))

theorem powers_ordered (A : Shape) {R : ℝ} {p h : ℕ} (hr : 1 < R)
    (hp : 0 < p) (hw : A.W = profile R p) (hu : A.U = profile R h)
    (ho : A.T.phi.Controls) (hi : A.Interior R) : A.Ordered := by
  apply A.ordered hi
  · exact fun s _ => by rw [hw]; exact profile_nonneg hr _ _
  · exact fun s hs => by rw [hw]; exact profile_zero hp hs.le
  intro a b t ha hab hb hs he
  rw [hu]
  exact A.T.phi.nonpos ho hs he (profile_nonneg hr _ _)
    (profile_bound _ hr ha (hab.trans hb)) (profile_nonneg hr _ _)
    (profile_bound _ hr (ha.trans hab) hb)
end Shape

namespace Input
variable (D : Input) (p h : ℕ)

def reduced (x : ℝ) :=
  -(D.g.val * (x^p * D.ang.T.phi.val 1 (x^h) (x^h) + 2*D.ang.T.origin (x^h)))

def reducedF (x : Form) : Form :=
  let u := x.pow h
  let t := D.ang.T
  let O := (t.cx.form.add (u.mul t.cy.form)).add ((u.pow 2).mul t.cz.form)
  let L := t.phi.tensorF (Form.num 1) u (u.pow 2) u (u.pow 2)
  (D.g.form.mul (((x.pow p).mul L).add ((Form.num 2).mul O))).neg

theorem reduced_ev (v : ℝ) (x : Form) :
    eval v (D.reducedF p h x) = D.reduced p h (eval v x) := by
  simp only [reducedF,eval,Six.tensor_ev,Value.ev,Six.tensor_val,Int.cast_ofNat,
      Int.cast_one,reduced,Terms.origin]

def contactGoal :=
  let s := D.offset.mul var
  let x := SquareCert.complement
  let y := (x.pow p).mul (D.reducedF p h x)
  (((expAux (Form.num D.a) 0 164).mul (expAux s 0 91)).mul y).add
    (D.aF ((Form.num D.a).add s)).neg

theorem contact (hc : OnInterval (D.contactGoal p h)) (hr : OnInterval (D.reducedF p h var))
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    D.A (D.a+D.a*D.inc.val*w) ≤ Real.exp (D.a+D.a*D.inc.val*w) *
      ((1-w)^p * D.reduced p h (1-w)) := by
  have he : eval w (Form.num D.a) = D.a := by simp [eval]
  have he' : eval w (D.offset.mul var) = D.a*D.inc.val*w := by rw [eval,offset_ev,eval]
  have hh : eval w SquareCert.complement = 1-w := by
    simp only [SquareCert.complement,eval,Int.cast_one,sub_eq_add_neg]
  have htest := hc w hw hw1
  simp only [contactGoal,eval,a_ev,reduced_ev,offset_ev,hh,Int.cast_natCast] at htest
  have h1 := expAux_bounds (s := Form.num D.a) (x := w) (by rw [he]; positivity) 164
  have ht := D.inc.pos
  have h2 := expAux_bounds (s := D.offset.mul var) (x := w) (by rw [he']; positivity) 91
  rw [he] at h1
  rw [he'] at h2
  have hp := mul_le_mul h1.2 h2.2 h2.1 (Real.exp_pos _).le
  rw [← Real.exp_add] at hp
  have hz : 0 ≤ 1-w := sub_nonneg.mpr hw1
  have ha := hr (1-w) hz (by linarith)
  rw [reduced_ev,eval] at ha
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg hz p) ha))
  exact sub_nonneg.mp (by rw [sub_eq_add_neg]; exact htest)

theorem power_diag (hc : OnInterval (D.contactGoal p h))
    (hr : OnInterval (D.reducedF p h var))
    (hp : D.ang.W = profile D.R p) (hh : D.ang.U = profile D.R h) : D.Diagonal := by
  intro s hs hs'
  let w := (s-1)/D.inc.val
  have ht := D.inc.pos
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hs) ht.le
  have h1 : w ≤ 1 := (div_le_iff₀ ht).mpr (by unfold R at hs'; linarith)
  have e (j : ℕ) : profile D.R j s = (1-w)^j := by
    rw [profile_active j hs']
    congr 1
    unfold R w
    rw [add_sub_cancel_left]
    field_simp
    ring
  have hg := D.contact p h hc hr w hw h1
  have eq : D.a+D.a*D.inc.val*w = D.a*s := by
    unfold w
    rw [mul_assoc,mul_div_cancel₀ _ ht.ne']
    ring
  rw [eq] at hg
  refine hg.trans_eq ?_
  rw [Shape.diag,hp,hh,e,e,reduced]
  ring
end Input

end
end PackingM
