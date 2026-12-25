module

public import PackingM.Jets

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
namespace J

def price (a b : J) :=
  mag a.c * b.e + mag b.c * a.e + a.lin*(b.quad+b.e) +
    (a.quad+a.e)*(b.lin+(b.quad+b.e))

theorem price_val (a b : J) :
    (a.price b:ℝ)/(S:ℝ)^2 =
      |a.real.c| * raw b.e + |b.real.c| * raw a.e +
      a.real.L*(b.real.M + raw b.e) +
      (a.real.M + raw a.e)*(b.real.L + (b.real.M + raw b.e)) := by
  change _ = |val a.c| * raw b.e + |val b.c| * raw a.e + _ + _
  rw [← raw_mag,← raw_mag,← raw_lin,← raw_lin,← raw_quad,← raw_quad]
  simp only [price,raw,Nat.cast_add,Nat.cast_mul]
  ring

theorem Holds.mul {a b : J} {t : Point} {x y : ℝ} (ha : a.Holds t x) (hb : b.Holds t y) :
    (a.mul b).Holds t (x*y) := by
  intro g
  obtain ⟨p,hc,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz⟩ := guard (product a b) g
  dsimp only [product] at p hc hx hy hz hxx hyy hzz hxy hxz hyz
  obtain ⟨p1,p2⟩ := Bool.and_eq_true_iff.mp p
  have hh := Q.dropped a.real b.real t (ha p1) (hb p2)
  rw [← price_val] at hh
  have he : |(a.real.mul b.real).value t - (a.mul b).real.value t| ≤ 10*tick :=
    Q.round_error _ _ t tick (d1_val hc) (d2_val hx) (d2_val hy) (d2_val hz)
      (d3_val hxx) (d3_val hyy) (d3_val hzz)
      (d4_val hxy) (d4_val hxz) (d4_val hyz)
  have h := band hh he
  rw [sub_add_sub_cancel] at h
  have hq := error_ceil (a.price b) 10
  rw [Nat.cast_ofNat] at hq
  exact h.trans hq

def number (a : ℕ) : J := ⟨a,B,B,B,B,B,B,B,B,B,0,true⟩
def one := number (B ⊞ S)
def zero := number B

theorem const_ok {t : Point} (a : ℕ) : (number a).Holds t (val a) := by
  intro _
  simp [number,real,Q.value,Q.line,Q.quad,val_zero,raw]

theorem zero_ok {t : Point} : zero.Holds t 0 := by
  have h := const_ok (t:=t) B
  rw [val_zero] at h
  exact h

theorem one_ok {t : Point} : one.Holds t 1 := by
  have h := const_ok (t:=t) (B+S)
  rw [val_offset,raw_scale] at h
  exact h

def inflate (a : J) (e : ℕ) (valid : Bool := true) :=
  {a with e := a.e ⊞ e, ok := a.ok && valid}

theorem Holds.inflate {t : Point} {a : J} {x y : ℝ} {e : ℕ}
    {valid : Bool} (ha : a.Holds t x) (h : valid = true → a.ok = true → |y-x| ≤ raw e) :
    (a.inflate e valid).Holds t y := by
  intro p
  obtain ⟨p1,p2⟩ := Bool.and_eq_true_iff.mp (show (a.ok && valid) = true from p)
  have hx := band (h p2 p1) (ha p1)
  rw [sub_add_sub_cancel,add_comm,←raw_add] at hx
  exact hx

def pow : ℕ → J → J
  | 0, _ => one
  | n+1, a => (pow n a).mul a

theorem Holds.pow {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) (n : ℕ) :
    (J.pow n a).Holds t (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_ok
  | succ n ih => rw [pow_succ];exact ih.mul ha



def p2 (a : J) := a.mul a
theorem Holds.p2 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p2.Holds t (x^2) := by
  rw [show 2=1+1 by decide,pow_add,pow_one]
  exact ha.mul ha

def p3 (a : J) := a.p2.mul a
theorem Holds.p3 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p3.Holds t (x^3) := by
  rw [show 3=2+1 by decide,pow_add,pow_one]
  exact ha.p2.mul ha

def p4 (a : J) := a.p2.mul a.p2
theorem Holds.p4 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p4.Holds t (x^4) := by
  rw [show 4=2+2 by decide,pow_add]
  exact ha.p2.mul ha.p2

def p6 (a : J) := a.p3.mul a.p3
theorem Holds.p6 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p6.Holds t (x^6) := by
  rw [show 6=3+3 by decide,pow_add]
  exact ha.p3.mul ha.p3

def p12 (a : J) := a.p6.mul a.p6
theorem Holds.p12 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p12.Holds t (x^12) := by
  rw [show 12=6+6 by decide,pow_add]
  exact ha.p6.mul ha.p6

def p24 (a : J) := a.p12.mul a.p12
theorem Holds.p24 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p24.Holds t (x^24) := by
  rw [show 24=12+12 by decide,pow_add]
  exact ha.p12.mul ha.p12

def p48 (a : J) := a.p24.mul a.p24
theorem Holds.p48 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p48.Holds t (x^48) := by
  rw [show 48=24+24 by decide,pow_add]
  exact ha.p24.mul ha.p24

def p96 (a : J) := a.p48.mul a.p48
theorem Holds.p96 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p96.Holds t (x^96) := by
  rw [show 96=48+48 by decide,pow_add]
  exact ha.p48.mul ha.p48

def p192 (a : J) := a.p96.mul a.p96
theorem Holds.p192 {t : Point} {a : J} {x : ℝ} (ha : a.Holds t x) :
    a.p192.Holds t (x^192) := by
  rw [show 192=96+96 by decide,pow_add]
  exact ha.p96.mul ha.p96

end J

end Dyadic

end
end PackingM
