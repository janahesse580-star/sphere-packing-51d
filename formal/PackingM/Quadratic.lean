module

public import PackingM.Dyadic

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
/-- Variables of a centered unit box. -/
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : |x| ≤ 1
  hy : |y| ≤ 1
  hz : |z| ≤ 1

theorem Point.prod {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans (by simpa only [one_mul] using b)

theorem band {a b x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

theorem times {a b x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem once {a x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ 1) : |x*y| ≤ a := by
  simpa only [mul_one] using times hx hy

theorem self (x : ℝ) : |x| ≤ |x| := le_rfl

structure Q where
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

namespace Q
variable (u v : Q) (t : Point)

def line := u.x*t.x + u.y*t.y + u.z*t.z
def quad := u.xx*(t.x*t.x) + u.yy*(t.y*t.y) + u.zz*(t.z*t.z) +
    u.xy*(t.x*t.y) + u.xz*(t.x*t.z) + u.yz*(t.y*t.z)
def value := u.c + u.line t + u.quad t
def L := |u.x| + |u.y| + |u.z|
def M := |u.xx| + |u.yy| + |u.zz| + |u.xy| + |u.xz| + |u.yz|

theorem line_le : |u.line t| ≤ u.L :=
  band (band (once (self _) t.hx) (once (self _) t.hy)) (once (self _) t.hz)

theorem quad_le : |u.quad t| ≤ u.M :=
  band (band (band (band (band
    (once (self _) (Point.prod t.hx t.hx)) (once (self _) (Point.prod t.hy t.hy)))
    (once (self _) (Point.prod t.hz t.hz))) (once (self _) (Point.prod t.hx t.hy)))
    (once (self _) (Point.prod t.hx t.hz))) (once (self _) (Point.prod t.hy t.hz))

def add : Q := ⟨u.c+v.c,u.x+v.x,u.y+v.y,u.z+v.z,u.xx+v.xx,u.yy+v.yy,u.zz+v.zz,u.xy+v.xy,u.xz+v.xz,u.yz+v.yz⟩
def sub : Q := ⟨u.c-v.c,u.x-v.x,u.y-v.y,u.z-v.z,u.xx-v.xx,u.yy-v.yy,u.zz-v.zz,u.xy-v.xy,u.xz-v.xz,u.yz-v.yz⟩

def mul : Q :=
  ⟨u.c*v.c, u.c*v.x+u.x*v.c, u.c*v.y+u.y*v.c, u.c*v.z+u.z*v.c,
   u.c*v.xx+u.xx*v.c+u.x*v.x, u.c*v.yy+u.yy*v.c+u.y*v.y, u.c*v.zz+u.zz*v.c+u.z*v.z,
   u.c*v.xy+u.xy*v.c+u.x*v.y+u.y*v.x,
   u.c*v.xz+u.xz*v.c+u.x*v.z+u.z*v.x,
   u.c*v.yz+u.yz*v.c+u.y*v.z+u.z*v.y⟩

theorem add_val : (u.add v).value t = u.value t + v.value t := by
  unfold value line quad add
  dsimp only
  ring

theorem sub_val : (u.sub v).value t = u.value t - v.value t := by
  unfold value line quad sub
  dsimp only
  ring

theorem mul_val : (u.mul v).value t =
    u.c*v.c + (u.c*v.line t + u.line t*v.c) +
    (u.c*v.quad t + u.quad t*v.c + u.line t*v.line t) := by
  unfold value line quad mul
  dsimp only
  ring

theorem dropped {a b r s : ℝ} (ha : |a-u.value t| ≤ r) (hb : |b-v.value t| ≤ s) :
    |a*b - (u.mul v).value t| ≤
      |u.c| * s + |v.c| * r + u.L*(v.M+s) + (u.M+r)*(v.L+(v.M+s)) := by
  have h1 := band (u.quad_le t) ha
  have h2 := band (v.quad_le t) hb
  have g := band (band (band (times (self u.c) hb) (times (self v.c) ha))
    (times (u.line_le t) h2)) (times h1 (band (v.line_le t) h2))
  refine le_trans (le_of_eq ?_) g
  rw [mul_val]
  unfold value
  congr 1
  ring

theorem round_error (e : ℝ)
    (hc : |u.c-v.c| ≤ e)
    (hx : |u.x-v.x| ≤ e)
    (hy : |u.y-v.y| ≤ e)
    (hz : |u.z-v.z| ≤ e)
    (hxx : |u.xx-v.xx| ≤ e)
    (hyy : |u.yy-v.yy| ≤ e)
    (hzz : |u.zz-v.zz| ≤ e)
    (hxy : |u.xy-v.xy| ≤ e)
    (hxz : |u.xz-v.xz| ≤ e)
    (hyz : |u.yz-v.yz| ≤ e) :
    |u.value t - v.value t| ≤ 10*e := by
  have a := band (band (once hx t.hx) (once hy t.hy)) (once hz t.hz)
  have b := band (band (band (band (band
    (once hxx (Point.prod t.hx t.hx)) (once hyy (Point.prod t.hy t.hy)))
    (once hzz (Point.prod t.hz t.hz))) (once hxy (Point.prod t.hx t.hy)))
    (once hxz (Point.prod t.hx t.hz))) (once hyz (Point.prod t.hy t.hz))
  rw [← sub_val]
  have g := band (band hc a) b
  refine le_trans g (le_of_eq ?_)
  ring

end Q

end Dyadic

end
end PackingM
