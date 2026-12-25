module

public import PackingM.Assemble
public import PackingM.Volume

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open scoped Real ENNReal

namespace PosRat

def of (n : ℕ) (h : 0 < n) : PosRat := ⟨n,1,h,Nat.zero_lt_one⟩

def mul (x y : PosRat) : PosRat :=
  ⟨x.n*y.n,x.d*y.d,Nat.mul_pos x.ok.1 y.ok.1,Nat.mul_pos x.ok.2 y.ok.2⟩

def div (x y : PosRat) : PosRat :=
  ⟨x.n*y.d,x.d*y.n,Nat.mul_pos x.ok.1 y.ok.2,Nat.mul_pos x.ok.2 y.ok.1⟩

def add (x y : PosRat) : PosRat :=
  ⟨x.n*y.d+y.n*x.d,x.d*y.d,add_pos (Nat.mul_pos x.ok.1 y.ok.2) (Nat.mul_pos y.ok.1 x.ok.2),
   Nat.mul_pos x.ok.2 y.ok.2⟩

def pow (x : PosRat) (k : ℕ) : PosRat :=
  ⟨x.n^k,x.d^k,pow_pos x.ok.1 k,pow_pos x.ok.2 k⟩

abbrev below (x y : PosRat) := x.n*y.d < y.n*x.d

theorem lt {x y : PosRat} (h : x.below y) : x.val < y.val := by
  rw [val,val,div_lt_div_iff₀ (Nat.cast_pos.mpr x.ok.2) (Nat.cast_pos.mpr y.ok.2)]
  exact_mod_cast (show x.n*y.d < y.n*x.d from h)

theorem value_of (n : ℕ) (h : 0 < n) : (of n h).val = n := by simp [of,val]
theorem value_mul (x y : PosRat) : (x.mul y).val = x.val*y.val := by
  simp only [val,mul,Nat.cast_mul,div_mul_div_comm]
theorem value_div (x y : PosRat) : (x.div y).val = x.val/y.val := by
  simp only [val,div,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
theorem value_add (x y : PosRat) : (x.add y).val = x.val+y.val := by
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr x.ok.2
  have hy := Nat.cast_pos (α:=ℝ) |>.mpr y.ok.2
  simp only [val,add,Nat.cast_mul,Nat.cast_add]
  field_simp
theorem value_pow (x : PosRat) (k : ℕ) : (x.pow k).val = x.val^k := by
  simp only [val,pow,Nat.cast_pow,div_pow]

def enn (y : PosRat) : ℝ≥0∞ := y.n / (y.d:ℝ≥0∞)

theorem enn_eq (y : PosRat) : ENNReal.ofReal y.val = y.enn := by
  rw [val,enn,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr y.ok.2)]
  simp

def lowerPi : PosRat :=
  ⟨314159265358979323846264338327950288419716939937510582,10^53,by decide +kernel⟩
def upperPi : PosRat :=
  ⟨314159265358979323846264338327950288419716939937510583,10^53,by decide +kernel⟩

theorem lowerPi_val : lowerPi.val = piLo := by norm_num [lowerPi,val,piLo]
theorem upperPi_val : upperPi.val = piHi := by norm_num [upperPi,val,piHi]

end PosRat

namespace Input

open PosRat Certificate
variable (D : Input)

def T := (D.A₀.add D.S₀).div D.B₀
def param := PosRat.of D.a D.a_pos
def four := PosRat.of 4 (by decide)
def evenQ (k : ℕ) :=
  (D.T.mul ((D.param.div four).pow k)).div (PosRat.of k.factorial (Nat.factorial_pos k))
def oddQ (d k : ℕ) :=
  ((D.T.pow 2).mul (D.param.pow d)).div
    ((four.pow k).mul ((PosRat.of d.doubleFactorial (Nat.doubleFactorial_pos d)).pow 2))

theorem even_val (k : ℕ) : (D.evenQ k).val = evenValue D.T.val D.a k := by
  simp only [evenQ,evenValue,param,four,value_div,value_mul,value_pow,value_of,Nat.cast_ofNat]

theorem odd_val (d k : ℕ) : (D.oddQ d k).val = oddScaled D.T.val D.a d k := by
  simp only [oddQ,oddScaled,param,four,value_div,value_mul,value_pow,value_of,Nat.cast_ofNat]

namespace Checks
variable {D : Input} {d : ℕ} (h : Checks d D)

theorem ratio_eq : h.cert.ratio = D.T.val := by
  change (D.A 0 + D.ang.K D.g.val h.dimension 0 0) / D.B 0 = _
  rw [h.a_zero,h.b_zero,T,value_div,value_add,h.at_origin]

end Checks
end Input

end
end PackingM
