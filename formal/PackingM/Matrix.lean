module

public import PackingM.Mixed

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form Harmonic
namespace Mixed.Terms

variable (a : Terms) (d : ℕ) (s : ℝ)

def signal (v w : F) := mix d s v w 0 a.rows / a.den

theorem transposed (v w : F) : a.signal d s v w = a.signal d s w v := by
  rw [signal,signal,flip]

theorem signal_left (u w : ℝ) (b : F) :
    a.signal d s (vector w u) b =
      w*(a.signal d s X b + u*a.signal d s Y b + u^2*a.signal d s Z b) := by
  simp only [signal,left,mul_div_assoc,add_div]

theorem signal_right (u w : ℝ) (b : F) :
    a.signal d s b (vector w u) =
      w*(a.signal d s b X + u*a.signal d s b Y + u^2*a.signal d s b Z) := by
  simp only [signal,right,mul_div_assoc,add_div]

structure Checked (n : ℕ) (A : Terms) : Prop where
  oo : Verified (2^8192) (A.entry n Row.o Row.o) A.charge.form = true
  oa : Verified (2^8192) (A.entry n Row.o Row.a) A.cx.form = true
  ob : Verified (2^8192) (A.entry n Row.o Row.b) A.cy.form = true
  oc : Verified (2^8192) (A.entry n Row.o Row.c) A.cz.form = true
  aa : Verified (2^8192) (A.entry n Row.a Row.a) (A.phi.xx.form var) = true
  ab : Verified (2^8192) (A.entry n Row.a Row.b) (A.phi.xy.form var) = true
  ac : Verified (2^8192) (A.entry n Row.a Row.c) (A.phi.xz.form var) = true
  bb : Verified (2^8192) (A.entry n Row.b Row.b) (A.phi.yy.form var) = true
  bc : Verified (2^8192) (A.entry n Row.b Row.c) (A.phi.yz.form var) = true
  cc : Verified (2^8192) (A.entry n Row.c Row.c) (A.phi.zz.form var) = true

namespace Checked
variable {a : Terms} {d : ℕ} (h : Checked d a)
include h

theorem at_zero (t : ℝ) : a.signal d t O O = a.charge.val :=
  (agrees h.oo t).trans (Value.ev _ _)

theorem at_one (t u w : ℝ) : a.signal d t O (vector w u) = w * a.origin u := by
  have hx : a.signal d t O X = a.cx.val := (agrees h.oa t).trans (Value.ev _ _)
  have hy : a.signal d t O Y = a.cy.val := (agrees h.ob t).trans (Value.ev _ _)
  have hz : a.signal d t O Z = a.cz.val := (agrees h.oc t).trans (Value.ev _ _)
  rw [signal_right,hx,hy,hz,origin]

theorem both (t u v b c : ℝ) : a.signal d t (vector b u) (vector c v) =
    b*c*a.phi.val t u v := by
  have haa : a.signal d t X X = a.phi.xx.val t :=
    (agrees h.aa t).trans (Poly.ev _ _ _)
  have hab : a.signal d t X Y = a.phi.xy.val t :=
    (agrees h.ab t).trans (Poly.ev _ _ _)
  have hac : a.signal d t X Z = a.phi.xz.val t :=
    (agrees h.ac t).trans (Poly.ev _ _ _)
  have hbb : a.signal d t Y Y = a.phi.yy.val t :=
    (agrees h.bb t).trans (Poly.ev _ _ _)
  have hbc : a.signal d t Y Z = a.phi.yz.val t :=
    (agrees h.bc t).trans (Poly.ev _ _ _)
  have hcc : a.signal d t Z Z = a.phi.zz.val t :=
    (agrees h.cc t).trans (Poly.ev _ _ _)
  simp only [signal_left,signal_right,transposed a d t Y X,transposed a d t Z X,
    transposed a d t Z Y,haa,hab,hac,hbb,hbc,hcc,Six.val]
  ring
end Checked

end Mixed.Terms

end
end PackingM
