module

public import PackingM.Upper

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
/-- A closed interval in nonnegative ticks. Reversed endpoints denote the empty set. -/
structure Span where
  lo : ℕ
  hi : ℕ

namespace Span
def unit : Span := ⟨0,S⟩
variable (a : Span)

def mid := (a.lo ⊞ a.hi) ⊘ 2
def rad := a.hi ⊟ a.mid
def left : Span := ⟨a.lo,a.mid⟩
def right : Span := ⟨a.mid,a.hi⟩
def In (x : ℝ) := raw a.lo ≤ x ∧ x ≤ raw a.hi
def atPt (t : ℝ) := raw a.mid + raw a.rad * t

theorem unit_iff (x : ℝ) : unit.In x ↔ 0 ≤ x ∧ x ≤ 1 := by
  simp only [In,unit,raw_scale,show raw 0 = 0 by simp [raw]]

theorem either {x : ℝ} (h : a.In x) : a.left.In x ∨ a.right.In x := by
  rcases le_total x (raw a.mid) with l | r
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨r,h.2⟩

theorem rep {x : ℝ} (h : a.In x) : ∃ t, |t| ≤ 1 ∧ a.atPt t = x := by
  have u : a.hi ≤ a.mid+a.rad := by
    change a.hi ≤ (a.lo+a.hi)/2 + (a.hi-(a.lo+a.hi)/2)
    omega
  have l : a.mid ≤ a.lo+a.rad := by
    change (a.lo+a.hi)/2 ≤ a.lo + (a.hi-(a.lo+a.hi)/2)
    omega
  have hu := raw_mono u
  have hl := raw_mono l
  rw [raw_add] at hu hl
  have hv : |x-raw a.mid| ≤ raw a.rad := by
    rw [abs_le]; constructor <;> linarith only [h.1,h.2,hu,hl]
  rcases (raw_nonneg a.rad).eq_or_lt with z | p
  · have hh := abs_nonpos_iff.mp (hv.trans z.ge)
    exact ⟨0,by simp,by rw [atPt,mul_zero,add_zero]; exact (sub_eq_zero.mp hh).symm⟩
  · refine ⟨(x-raw a.mid)/raw a.rad,?_,?_⟩
    · rw [abs_div,abs_of_pos p,div_le_one p];exact hv
    · rw [atPt,mul_div_cancel₀ _ p.ne',add_sub_cancel]

def X : J := ⟨B ⊞ a.mid,B ⊞ a.rad,B,B,B,B,B,B,B,B,0,true⟩
def Y : J := ⟨B ⊞ a.mid,B,B ⊞ a.rad,B,B,B,B,B,B,B,0,true⟩
def Z : J := ⟨B ⊞ a.mid,B,B,B ⊞ a.rad,B,B,B,B,B,B,0,true⟩

theorem X_ok (p : Point) : a.X.Holds p (a.atPt p.x) := by
  intro _
  simp only [X,J.real,Q.value,Q.line,Q.quad,val_zero,zero_mul,add_zero]
  change |a.atPt p.x - (val (B+a.mid) + val (B+a.rad)*p.x)| ≤ raw 0
  rw [val_offset,val_offset,atPt,sub_self,abs_zero]
  exact raw_nonneg _

theorem Y_ok (p : Point) : a.Y.Holds p (a.atPt p.y) := by
  intro _
  simp only [Y,J.real,Q.value,Q.line,Q.quad,val_zero,zero_mul,add_zero,zero_add]
  change |a.atPt p.y - (val (B+a.mid) + val (B+a.rad)*p.y)| ≤ raw 0
  rw [val_offset,val_offset,atPt,sub_self,abs_zero]
  exact raw_nonneg _

theorem Z_ok (p : Point) : a.Z.Holds p (a.atPt p.z) := by
  intro _
  simp only [Z,J.real,Q.value,Q.line,Q.quad,val_zero,zero_mul,add_zero,zero_add]
  change |a.atPt p.z - (val (B+a.mid) + val (B+a.rad)*p.z)| ≤ raw 0
  rw [val_offset,val_offset,atPt,sub_self,abs_zero]
  exact raw_nonneg _

end Span

structure Box where
  x : Span
  y : Span
  z : Span

namespace Box

def unit : Box := ⟨Span.unit,Span.unit,Span.unit⟩
def Covers (D : Box) (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ x y z, D.x.In x → D.y.In y → D.z.In z → P x y z

theorem rep {D : Box} {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ p : Point, P (D.x.atPt p.x) (D.y.atPt p.y) (D.z.atPt p.z)) : D.Covers P := by
  intro x y z hx hy hz
  obtain ⟨u,hu,rfl⟩ := D.x.rep hx
  obtain ⟨v,hv,rfl⟩ := D.y.rep hy
  obtain ⟨w,hw,rfl⟩ := D.z.rep hz
  exact h ⟨u,v,w,hu,hv,hw⟩

theorem covers_point {D : Box} {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ p : Point, D.x.In (D.x.atPt p.x) → D.y.In (D.y.atPt p.y) →
      D.z.In (D.z.atPt p.z) → P (D.x.atPt p.x) (D.y.atPt p.y) (D.z.atPt p.z)) : D.Covers P := by
  intro x y z hx hy hz
  obtain ⟨u,hu,rfl⟩ := D.x.rep hx
  obtain ⟨v,hv,rfl⟩ := D.y.rep hy
  obtain ⟨w,hw,rfl⟩ := D.z.rep hz
  exact h ⟨u,v,w,hu,hv,hw⟩ hx hy hz

variable (D : Box) {P : ℝ → ℝ → ℝ → Prop}

theorem splitX (l : Covers { D with x := D.x.left } P)
    (r : Covers { D with x := D.x.right } P) : D.Covers P := by
  intro x y z hx hy hz
  rcases D.x.either hx with h | h
  · exact l x y z h hy hz
  · exact r x y z h hy hz

theorem splitY (l : Covers { D with y := D.y.left } P)
    (r : Covers { D with y := D.y.right } P) : D.Covers P := by
  intro x y z hx hy hz
  rcases D.y.either hy with h | h
  · exact l x y z hx h hz
  · exact r x y z hx h hz

theorem splitZ (l : Covers { D with z := D.z.left } P)
    (r : Covers { D with z := D.z.right } P) : D.Covers P := by
  intro x y z hx hy hz
  rcases D.z.either hz with h | h
  · exact l x y z hx hy h
  · exact r x y z hx hy h

end Box

end Dyadic

end
end PackingM
