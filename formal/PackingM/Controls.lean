module

public import PackingM.Input

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open Form
namespace Mixed
namespace Six

variable (D : Six)

def tensor (s u v x y : ℝ) :=
  D.xx.val s + D.xy.val s * (u+x) + D.xz.val s * (v+y) +
    D.yy.val s * (u*x) + D.yz.val s * (u*y+v*x) + D.zz.val s * (v*y)

def tensorF (s u v x y : Form) : Form :=
  (((((D.xx.form s).add ((D.xy.form s).mul (u.add x))).add
      ((D.xz.form s).mul (v.add y))).add ((D.yy.form s).mul (u.mul x))).add
      ((D.yz.form s).mul ((u.mul y).add (v.mul x)))).add ((D.zz.form s).mul (v.mul y))

theorem tensor_ev (t : ℝ) (s u v x y : Form) :
    eval t (D.tensorF s u v x y) =
    D.tensor (eval t s) (eval t u) (eval t v) (eval t x) (eval t y) := by
  simp only [tensorF,eval,Poly.ev,tensor]

theorem tensor_val (s u v : ℝ) : D.tensor s u (u^2) v (v^2) = D.val s u v := by
  unfold tensor val
  ring

theorem swap (s u v x y : ℝ) : D.tensor s u v x y = D.tensor s x y u v := by
  unfold tensor
  ring

theorem bernstein {s u x y : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1)
    (a : D.tensor s 0 0 x y ≤ 0) (b : D.tensor s (1/2) 0 x y ≤ 0)
    (c : D.tensor s 1 1 x y ≤ 0) : D.tensor s u (u^2) x y ≤ 0 := by
  have e : D.tensor s u (u^2) x y =
      (1-u)^2 * D.tensor s 0 0 x y +
      (2*u*(1-u)) * D.tensor s (1/2) 0 x y + u^2 * D.tensor s 1 1 x y := by
    unfold tensor
    ring
  rw [e]
  have hp := sub_nonneg.mpr h1
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) a)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) b))
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) c)

def control (i j k l : ℕ) : Form :=
  (D.tensorF ((Form.num (-1)).add (((Form.num 3).frac 2).mul var))
    ((Form.num i).frac 2) (Form.num j) ((Form.num k).frac 2) (Form.num l)).neg

theorem of_control {i j k l : ℕ} (h : OnInterval (D.control i j k l)) {s : ℝ}
    (hs : -1 ≤ s) (he : s ≤ 1/2) :
    D.tensor s (i/2) j (k/2) l ≤ 0 := by
  have g := h (2*(s+1)/3) (by linarith) (by linarith)
  simp only [control,eval,tensor_ev,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Int.cast_natCast,Nat.cast_ofNat,neg_nonneg] at g
  rwa [show -1+3/2*(2*(s+1)/3)=s by ring] at g

structure Controls (B : Six) : Prop where
  aa : OnInterval (B.control 0 0 0 0)
  ab : OnInterval (B.control 0 0 1 0)
  ac : OnInterval (B.control 0 0 2 1)
  bb : OnInterval (B.control 1 0 1 0)
  bc : OnInterval (B.control 1 0 2 1)
  cc : OnInterval (B.control 2 1 2 1)

theorem nonpos (h : D.Controls) {s u v : ℝ} (hs : -1 ≤ s) (he : s ≤ 1/2)
    (hu : 0 ≤ u) (h1 : u ≤ 1) (hv : 0 ≤ v) (h2 : v ≤ 1) :
    D.val s u v ≤ 0 := by
  have aa := D.of_control h.aa hs he
  have ab := D.of_control h.ab hs he
  have ac := D.of_control h.ac hs he
  have bb := D.of_control h.bb hs he
  have bc := D.of_control h.bc hs he
  have cc := D.of_control h.cc hs he
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,zero_div,
    show (2:ℝ)/2=1 by norm_num] at aa ab ac bb bc cc
  rw [← tensor_val]
  apply D.bernstein hu h1
  · rw [D.swap]
    apply D.bernstein hv h2 aa
    · rw [D.swap]; exact ab
    · rw [D.swap]; exact ac
  · rw [D.swap]
    apply D.bernstein hv h2 ab bb
    rw [D.swap]; exact bc
  rw [D.swap]
  exact D.bernstein hv h2 ac bc cc

end Six
end Mixed

end
end PackingM
