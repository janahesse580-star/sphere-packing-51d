module

public import PackingM.Series
public import PackingM.Controls

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
open PackingBase Form Mixed

/-- All six power-basis entries evaluated around a shared dyadic center. -/
structure Panel where
  center : ℕ
  xx : Series
  xy : Series
  xz : Series
  yy : Series
  yz : Series
  zz : Series

namespace Panel
variable (T : Panel)

structure OK (V : Six) : Prop where
  xx : T.xx.agrees T.center (V.xx.form var) = true
  xy : T.xy.agrees T.center (V.xy.form var) = true
  xz : T.xz.agrees T.center (V.xz.form var) = true
  yy : T.yy.agrees T.center (V.yy.form var) = true
  yz : T.yz.agrees T.center (V.yz.form var) = true
  zz : T.zz.agrees T.center (V.zz.form var) = true

def apply (s x y : J) : J :=
  let m := x.add y
  let n := x.mul y
  let a := T.xx.apply s T.center
  let b := (T.xy.apply s T.center).mul m
  let c := (T.xz.apply s T.center).mul ((x.mul x).add (y.mul y))
  let d := (T.yy.apply s T.center).mul n
  let e := (T.yz.apply s T.center).mul (n.mul m)
  let f := (T.zz.apply s T.center).mul (n.mul n)
  ((((a.add b).add c).add d).add e).add f

theorem entry {u : Series} {k : ℕ} {W : Poly} {a : J} {p : Point} {s : ℝ}
    (hh : u.agrees k (W.form var) = true) (hs : a.Holds p s) :
    (u.apply a k).Holds p (W.val s) := by
  have h := u.verified hh hs
  rwa [Poly.ev,eval] at h

theorem verify {V : Six} {a b c : J} {p : Point} {s x y : ℝ}
    (h : T.OK V) (hs : a.Holds p s) (hx : b.Holds p x) (hy : c.Holds p y) :
    (T.apply a b c).Holds p (V.val s x y) := by
  have hm := hx.add hy
  have hn := hx.mul hy
  have ha := entry h.xx hs
  have hb := (entry h.xy hs).mul hm
  have hc := (entry h.xz hs).mul ((hx.mul hx).add (hy.mul hy))
  have hd := (entry h.yy hs).mul hn
  have he := (entry h.yz hs).mul (hn.mul hm)
  have hf := (entry h.zz hs).mul (hn.mul hn)
  rw [Six.val,mul_assoc (V.yz.val s),sq,sq,sq]
  exact ((((ha.add hb).add hc).add hd).add he).add hf

end Panel

/-- Dynamic selection affects tightness only. Every usable entry is validated. -/
structure Grid (V : Six) where
  panel : ℕ → Panel
  valid : ∀ i, (panel i).OK V

end Dyadic

end
end PackingM
