module

public import PackingM.Panel
public import PackingM.Cover
public import PackingM.InvRoot

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
namespace J

def half := number (B ⊞ (S ⊘ 2))
def fraction := (number (B ⊞ ((6 ⊠ S) ⊘ 13))).inflate 1
def dist (r : J) := one.add ((one.sub r).mul fraction)

theorem half_ok {p : Point} : half.Holds p (1/2) := by
  have e : val (B+S/2) = 1/2 := by norm_num [val,B,S]
  have h := const_ok (t:=p) (B+S/2)
  rw [e] at h
  exact h

theorem fraction_ok {p : Point} : fraction.Holds p (6/13) := by
  apply (const_ok (B+(6*S)/13)).inflate
  intro _ _
  norm_num [val,raw,S,B]

def fast (a : J) (n : ℕ) :=
  if n = 12 then a.p12 else if n = 6 then a.p6 else if n = 4 then a.p4 else pow n a

theorem Holds.fast {p : Point} {x : ℝ} {a : J} (ha : a.Holds p x) (n : ℕ) :
    (a.fast n).Holds p (x^n) := by
  unfold J.fast
  split
  · subst n; exact ha.p12
  split
  · subst n; exact ha.p6
  split
  · subst n; exact ha.p4
  exact ha.pow n

def cosineJ (a b c x y : J) := ((((a.add b).sub c).mul x).mul y).mul half

theorem Holds.cosineJ {p : Point} {a b c x y : J} {u v w : ℝ} (ha : a.Holds p u)
    (hb : b.Holds p v) (hc : c.Holds p w)
    (hx : x.Holds p (1/Real.sqrt u)) (hy : y.Holds p (1/Real.sqrt v)) :
    (J.cosineJ a b c x y).Holds p (cosine u v w) := by
  rw [show cosine u v w =
      (u+v-w)*(1/Real.sqrt u)*(1/Real.sqrt v)*(1/2) by
        simp only [cosine,div_eq_mul_inv,mul_inv_rev];ring]
  exact ((((ha.add hb).sub hc).mul hx).mul hy).mul half_ok

end J

def arg (x : ℝ) := 1 + (1-x)*(6/13)

theorem arg_one {x : ℝ} (hx : UnitArg x) : 1 ≤ arg x := by
  unfold arg
  linarith only [hx.2]

theorem J.Holds.dist {p : Point} {a : J} {x : ℝ} (ha : a.Holds p x) :
    a.dist.Holds p (arg x) := J.one_ok.add ((J.one_ok.sub ha).mul J.fraction_ok)

theorem unit_mul {x y : ℝ} (a : UnitArg x) (b : UnitArg y) : UnitArg (x*y) :=
  ⟨mul_nonneg a.1 b.1,(mul_le_of_le_one_right a.1 b.2).trans a.2⟩

open Mixed
structure Hints where
  x : ℕ
  y : ℕ
  z : ℕ
  i : ℕ
  j : ℕ
  k : ℕ

def compact (V : Six) (p h : ℕ) (r v w : ℝ) :=
  let s := r*v
  let t := s*w
  let a := arg r
  let b := arg s
  let c := arg t
  V.val (cosine a b c) (r^h) (s^h) +
  w^p * (V.val (cosine a c b) (r^h) (t^h) +
    v^p * V.val (cosine b c a) (s^h) (t^h))

namespace Grid
variable {V : Six} (g : Grid V) (p h : ℕ)

def model (T : Hints) (r v w : J) : J :=
  let s := r.mul v
  let t := s.mul w
  let a := r.dist
  let b := s.dist
  let c := t.dist
  let x := a.invRoot T.x
  let y := b.invRoot T.y
  let z := c.invRoot T.z
  let C := J.cosineJ a b c x y
  let B' := J.cosineJ a c b x z
  let A := J.cosineJ b c a y z
  let E := (g.panel T.i).apply C (r.fast h) (s.fast h)
  let F := (g.panel T.j).apply B' (r.fast h) (t.fast h)
  let G := (g.panel T.k).apply A (s.fast h) (t.fast h)
  E.add ((w.fast p).mul (F.add ((v.fast p).mul G)))

theorem model_ok (T : Hints) {a b c : J} {t : Point} {r v w : ℝ}
    (ha : a.Holds t r) (hb : b.Holds t v) (hc : c.Holds t w)
    (hr : UnitArg r) (hv : UnitArg v) (hw : UnitArg w) :
    (g.model p h T a b c).Holds t (compact V p h r v w) := by
  have hs := ha.mul hb
  have ht := hs.mul hc
  have hx := ha.dist.invRoot (arg_one hr) T.x
  have hy := hs.dist.invRoot (arg_one (unit_mul hr hv)) T.y
  have hz := ht.dist.invRoot (arg_one (unit_mul (unit_mul hr hv) hw)) T.z
  have EC := ha.dist.cosineJ hs.dist ht.dist hx hy
  have EB := ha.dist.cosineJ ht.dist hs.dist hx hz
  have EA := hs.dist.cosineJ ht.dist ha.dist hy hz
  have E := (g.panel T.i).verify (g.valid T.i) EC (ha.fast h) (hs.fast h)
  have F := (g.panel T.j).verify (g.valid T.j) EB (ha.fast h) (ht.fast h)
  have G := (g.panel T.k).verify (g.valid T.k) EA (hs.fast h) (ht.fast h)
  exact E.add ((hc.fast p).mul (F.add ((hb.fast p).mul G)))

def check (D : Box) (T : Hints) :=
  (g.model p h T D.x.X D.y.Y D.z.Z).test

theorem local_ok (D : Box) (T : Hints) (he : g.check p h D T = true) :
    D.Covers (Target (compact V p h)) := by
  apply Box.rep
  intro t hr hv hw
  exact (g.model_ok p h T (D.x.X_ok t) (D.y.Y_ok t) (D.z.Z_ok t) hr hv hw).nonpos he

theorem global_ok (D : Box) (tree : Tree Hints)
    (he : tree.verify (g.check p h) D = true) : D.Covers (Target (compact V p h)) :=
  Tree.sound _ (g.local_ok p h) D tree he

end Grid

end Dyadic

end
end PackingM
