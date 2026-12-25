module

public import PackingStudy.Outside

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

open Form
namespace Annulus

variable (D : Input) (p h : ℕ)

def activeTest (q : Mixed.Value) (l r : PosRat) :=
  let x := segment l r
  let w := (((x.add (Form.num D.a).neg).frac D.a).mul D.inc.inverse)
  let u := (Form.num 1).add w.neg
  let v := ((u.pow p).mul (D.reducedF p h u)).add q.form
  let e := (Input.expAux (Form.num D.a) 0 164).mul (Input.expAux (D.offset.mul w) 0 91)
  (e.mul v).add (D.aF x).neg

theorem active_aux (q : Mixed.Value) (hq : 0 ≤ q.val)
    (hr : OnInterval (D.reducedF p h var))
    {x t : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {w : Form} (he : t = D.a+D.a*D.inc.val*x) (v : ℝ) (hw : eval v w = x)
    (hc : D.A t ≤ eval v (Input.expAux (Form.num D.a) 0 164) *
      eval v (Input.expAux (D.offset.mul w) 0 91) *
        ((1-x)^p * D.reduced p h (1-x)+q.val)) :
    D.A t ≤ Real.exp t * ((1-x)^p * D.reduced p h (1-x)+q.val) := by
  have he₁ : eval v (Form.num D.a) = D.a := by simp [eval]
  have he₂ : eval v (D.offset.mul w) = D.a*D.inc.val*x := by rw [eval,Input.offset_ev,hw]
  have hI := D.inc.pos
  have h1 := Input.expAux_bounds (s:=Form.num D.a) (x:=v) (by rw [he₁]; positivity) 164
  have h2 := Input.expAux_bounds (s:=D.offset.mul w) (x:=v) (by rw [he₂]; positivity) 91
  rw [he₁] at h1
  rw [he₂] at h2
  have hh := mul_le_mul h1.2 h2.2 h2.1 (Real.exp_pos _).le
  rw [← Real.exp_add,← he] at hh
  have hh₀ := sub_nonneg.mpr hx1
  have h3 := hr (1-x) hh₀ (by linarith)
  rw [Input.reduced_ev,eval] at h3
  exact hc.trans (mul_le_mul_of_nonneg_right hh
    (add_nonneg (mul_nonneg (pow_nonneg hh₀ _) h3) hq))

theorem active {q : Mixed.Value} {l r : PosRat} (hq : 0 ≤ q.val)
    (hr : OnInterval (D.reducedF p h var))
    (hp : D.ang.W = profile D.R p) (hh : D.ang.U = profile D.R h)
    (hl : D.a ≤ l.val) (hu : r.val ≤ D.a*D.R)
    (hc : OnInterval (activeTest D p h q l r)) :
    ∀ t, l.val ≤ t → t ≤ r.val → residual D t ≤ q.val := by
  intro t ht ht'
  obtain ⟨v,hv,hv',he⟩ := exists_arg ht ht'
  let x := (t-D.a)/(D.a*D.inc.val)
  let w := ((((segment l r).add (Form.num D.a).neg).frac D.a).mul D.inc.inverse)
  have hx : eval v w = x := by
    simp only [w,eval,he,PosRat.inv_ev,Int.cast_natCast,x,← sub_eq_add_neg]
    ring
  have ha : (0:ℝ) < D.a := Nat.cast_pos.mpr D.a_pos
  have hi := D.inc.pos
  have heq : t = D.a+D.a*D.inc.val*x := by
    rw [show x=(t-D.a)/(D.a*D.inc.val) from rfl,mul_div_cancel₀ _ (mul_pos ha hi).ne']
    ring
  have hx₀ : 0 ≤ x := div_nonneg (sub_nonneg.mpr (hl.trans ht)) (mul_pos ha hi).le
  have hx₁ : x ≤ 1 := by
    apply (div_le_one (mul_pos ha hi)).mpr
    unfold Input.R at hu
    nlinarith only [ht',hu]
  have htest := hc v hv hv'
  unfold activeTest at htest
  rw [eval,eval,Input.a_ev,he,← sub_eq_add_neg,sub_nonneg] at htest
  have hh₁ : D.A t ≤ Real.exp t * ((1-x)^p * D.reduced p h (1-x)+q.val) := by
    refine active_aux D p h q hq hr hx₀ hx₁ heq v hx ?_
    unfold w at hx ⊢
    simp only [eval,← sub_eq_add_neg] at hx
    simpa only [eval,Input.reduced_ev,Int.cast_one,Mixed.Value.ev,← sub_eq_add_neg,hx] using htest
  have hs : t / D.a ≤ D.R := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact ht'.trans hu)
  have hvv (j : ℕ) : profile D.R j (t / D.a) = (1-x)^j := by
    rw [profile_active _ hs]
    congr 1
    unfold Input.R x
    rw [add_sub_cancel_left]
    field_simp
    ring
  rw [residual]
  apply transfer
  refine hh₁.trans_eq ?_
  rw [Shape.diag,hp,hh,hvv,hvv,Input.reduced]
  ring

end Annulus

end
end PackingStudy
