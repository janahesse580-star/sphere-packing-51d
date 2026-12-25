module

public import PackingM.Rounding
public import PackingM.Quadratic

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
structure J where
  c : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  xx : ℕ
  yy : ℕ
  zz : ℕ
  xy : ℕ
  xz : ℕ
  yz : ℕ
  e : ℕ
  ok : Bool

namespace J
variable (a b : J)

def real : Q := ⟨val a.c,val a.x,val a.y,val a.z,val a.xx,val a.yy,val a.zz,val a.xy,val a.xz,val a.yz⟩
def lin := mag a.x ⊞ mag a.y ⊞ mag a.z
def quad := mag a.xx ⊞ mag a.yy ⊞ mag a.zz ⊞ mag a.xy ⊞ mag a.xz ⊞ mag a.yz
def radius := a.lin ⊞ (a.quad ⊞ a.e)

theorem raw_lin : raw a.lin = a.real.L := by
  change raw (mag a.x + mag a.y + mag a.z) = _
  simp only [raw_add,raw_mag,real,Q.L]

theorem raw_quad : raw a.quad = a.real.M := by
  change raw (mag a.xx+mag a.yy+mag a.zz+mag a.xy+mag a.xz+mag a.yz) = _
  simp only [raw_add,raw_mag,real,Q.M]

theorem raw_radius : raw a.radius = a.real.L + (a.real.M + raw a.e) := by
  change raw (a.lin + (a.quad + a.e)) = _
  rw [raw_add,raw_add,raw_lin,raw_quad]

/-- Any natural subtraction that saturated at zero is rejected.
The flag of every input is propagated to the final polynomial. -/
def guarded := { a with ok := a.ok && decide (0 < a.c ⊠ a.x ⊠ a.y ⊠ a.z ⊠ a.xx ⊠ a.yy ⊠ a.zz ⊠ a.xy ⊠ a.xz ⊠ a.yz) }

theorem guard (h : a.guarded.ok = true) :
    a.ok = true ∧ 0 < a.c ∧ 0 < a.x ∧ 0 < a.y ∧ 0 < a.z ∧ 0 < a.xx ∧ 0 < a.yy ∧ 0 < a.zz ∧ 0 < a.xy ∧ 0 < a.xz ∧ 0 < a.yz := by
  change (a.ok && decide (0 < a.c*a.x*a.y*a.z*a.xx*a.yy*a.zz*a.xy*a.xz*a.yz)) = true at h
  simpa only [Bool.and_eq_true,decide_eq_true_eq,Nat.pos_iff_ne_zero,mul_ne_zero_iff,and_assoc] using h

def add := guarded ⟨plus a.c b.c,
    plus a.x b.x,
    plus a.y b.y,
    plus a.z b.z,
    plus a.xx b.xx,
    plus a.yy b.yy,
    plus a.zz b.zz,
    plus a.xy b.xy,
    plus a.xz b.xz,
    plus a.yz b.yz, a.e ⊞ b.e, a.ok && b.ok⟩

def sub := guarded ⟨minus a.c b.c,
    minus a.x b.x,
    minus a.y b.y,
    minus a.z b.z,
    minus a.xx b.xx,
    minus a.yy b.yy,
    minus a.zz b.zz,
    minus a.xy b.xy,
    minus a.xz b.xz,
    minus a.yz b.yz, a.e ⊞ b.e, a.ok && b.ok⟩

def product (a b : J) : J :=
  let p := a.quad  ⊞  a.e
  let q := b.quad  ⊞  b.e
  ⟨d1 a.c b.c,
   d2 a.c b.x a.x b.c,
   d2 a.c b.y a.y b.c,
   d2 a.c b.z a.z b.c,
   d3 a.c b.xx a.xx b.c a.x b.x,
   d3 a.c b.yy a.yy b.c a.y b.y,
   d3 a.c b.zz a.zz b.c a.z b.z,
   d4 a.c b.xy a.xy b.c a.x b.y a.y b.x,
   d4 a.c b.xz a.xz b.c a.x b.z a.z b.x,
   d4 a.c b.yz a.yz b.c a.y b.z a.z b.y,
   (mag a.c ⊠ b.e  ⊞  mag b.c ⊠ a.e  ⊞  a.lin ⊠ q  ⊞  p ⊠ (b.lin ⊞ q))  ⊘  S ⊞ 11, a.ok && b.ok⟩

def mul := guarded (product a b)

def Holds (t : Point) (x : ℝ) : Prop := a.ok = true → |x - a.real.value t| ≤ raw a.e

variable {a b} {t : Point} {x y : ℝ}

theorem Holds.center (h : a.Holds t x) (hp : a.ok = true) :
    |x-val a.c| ≤ raw a.radius := by
  have hh := band (a.real.line_le t) (band (a.real.quad_le t) (h hp))
  rw [raw_radius]
  refine le_trans (le_of_eq ?_) hh
  change |x-a.real.c| = _
  rw [Q.value]
  congr 1
  ring

theorem Holds.add (ha : a.Holds t x) (hb : b.Holds t y) :
    (a.add b).Holds t (x+y) := by
  intro g
  unfold J.add at g
  obtain ⟨p,hc,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz⟩ := guard _ g
  dsimp only at p hc hx hy hz hxx hyy hzz hxy hxz hyz
  obtain ⟨p1,p2⟩ := Bool.and_eq_true_iff.mp p
  have hv : (a.add b).real = a.real.add b.real := by
    simp only [J.add,guarded,real,Q.add,
      plus_val hc,plus_val hx,plus_val hy,plus_val hz,plus_val hxx,plus_val hyy,plus_val hzz,plus_val hxy,plus_val hxz,plus_val hyz]
  rw [hv,Q.add_val]
  change |x+y - _| ≤ raw (a.e+b.e)
  rw [raw_add,show x+y-(a.real.value t+b.real.value t) =
    (x-a.real.value t)+(y-b.real.value t) by ring]
  exact band (ha p1) (hb p2)

theorem Holds.sub (ha : a.Holds t x) (hb : b.Holds t y) :
    (a.sub b).Holds t (x-y) := by
  intro g
  unfold J.sub at g
  obtain ⟨p,hc,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz⟩ := guard _ g
  dsimp only at p hc hx hy hz hxx hyy hzz hxy hxz hyz
  obtain ⟨p1,p2⟩ := Bool.and_eq_true_iff.mp p
  have hv : (a.sub b).real = a.real.sub b.real := by
    simp only [J.sub,guarded,real,Q.sub,
      minus_val hc,minus_val hx,minus_val hy,minus_val hz,minus_val hxx,minus_val hyy,minus_val hzz,minus_val hxy,minus_val hxz,minus_val hyz]
  rw [hv,Q.sub_val]
  change |x-y - _| ≤ raw (a.e+b.e)
  rw [raw_add,show x-y-(a.real.value t-b.real.value t) =
    (x-a.real.value t)-(y-b.real.value t) by ring]
  exact (abs_sub _ _).trans (add_le_add (ha p1) (hb p2))

end J

end Dyadic

end
end PackingM
