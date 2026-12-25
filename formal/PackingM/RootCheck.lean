module

public import PackingM.Dyadic
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section


namespace Dyadic
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
namespace Root

def check (c r l q : ℕ) : Bool :=
  decide (B ⊞ S ≤ c) &&
  decide (r ⊠ r ⊠ (c ⊟ B) ≤ S ⊠ S ⊠ S) &&
  decide (S ⊠ S ⊠ S ≤ (r ⊞ 1) ⊠ (r ⊞ 1) ⊠ (c ⊟ B)) &&
  decide (l ≤ B) &&
  decide (2 ⊠ l ⊠ S ⊠ S ≤ r ⊠ r ⊠ r) &&
  decide ((r ⊞ 1) ⊠ (r ⊞ 1) ⊠ (r ⊞ 1) ≤ 2 ⊠ (l ⊞ 4) ⊠ S ⊠ S) &&
  decide (8 ⊠ q ⊠ S ⊠ S ⊠ S ⊠ S ≤ 3 ⊠ r ⊠ r ⊠ r ⊠ r ⊠ r) &&
  decide (3 ⊠ (r ⊞ 1) ⊠ (r ⊞ 1) ⊠ (r ⊞ 1) ⊠ (r ⊞ 1) ⊠ (r ⊞ 1) ≤
    8 ⊠ (q ⊞ 4) ⊠ S ⊠ S ⊠ S ⊠ S)

structure OK (c r l q : ℕ) : Prop where
  lower : B+S ≤ c
  lo : r*r*(c-B) ≤ S*S*S
  hi : S*S*S ≤ (r+1)*(r+1)*(c-B)
  small : l ≤ B
  llo : 2*l*S*S ≤ r*r*r
  lhi : (r+1)*(r+1)*(r+1) ≤ 2*(l+4)*S*S
  qlo : 8*q*S*S*S*S ≤ 3*r*r*r*r*r
  qhi : 3*(r+1)*(r+1)*(r+1)*(r+1)*(r+1) ≤ 8*(q+4)*S*S*S*S

variable {c r l q : ℕ}
theorem checked (h : check c r l q = true) : OK c r l q := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩ := h
  exact ⟨a,b,d,e,f,g,i,j⟩

variable (h : OK c r l q)
include h

theorem OK.center : 1 ≤ val c := by
  have hp := sr
  have hc : (B:ℝ) + S ≤ c := by exact_mod_cast h.lower
  rw [val,le_div_iff₀ hp]
  linarith only [hc]

theorem OK.interval : raw r ≤ 1/Real.sqrt (val c) ∧ 1/Real.sqrt (val c) ≤ raw (r+1) := by
  have hp := sr
  have hc := h.center
  have hc0 : 0 < val c := by linarith
  have hq := Real.sqrt_pos.mpr hc0
  have he : ∀ n : ℕ, (raw n * Real.sqrt (val c))^2 =
      (↑(n*n*(c-B)):ℝ)/(S:ℝ)^3 := by
    intro n
    rw [mul_pow,Real.sq_sqrt hc0.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub
      (show B ≤ c by have := h.lower;omega),val,raw]
    ring
  have h3 : (0:ℝ) < (S:ℝ)^3 := pow_pos hp _
  constructor
  · rw [le_div_iff₀ hq]
    have a := raw_nonneg r
    apply (sq_le_sq₀ (mul_nonneg a hq.le) zero_le_one).mp
    rw [he,one_pow,div_le_iff₀ h3,one_mul]
    exact_mod_cast (show r*r*(c-B) ≤ S^3 from h.lo.trans_eq (by ring))
  · rw [div_le_iff₀ hq]
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (raw_nonneg _) hq.le)).mp
    rw [he,one_pow,le_div_iff₀ h3,one_mul]
    exact_mod_cast (show S^3 ≤ (r+1)*(r+1)*(c-B) by simpa only [pow_succ,pow_zero,one_mul] using h.hi)

theorem OK.constant : |1/Real.sqrt (val c) - val (B+r)| ≤ tick := by
  have hq := h.interval
  rw [val_offset,abs_of_nonneg (sub_nonneg.mpr hq.1),sub_le_iff_le_add']
  have e : raw (r+1) = raw r + tick := by rw [raw_add,raw,raw,Nat.cast_one,tick]
  exact hq.2.trans_eq e

theorem OK.linear :
    |-(1/Real.sqrt (val c))^3/2 - val (B-l)| ≤ 4*tick := by
  have hp := sr
  have a : raw l ≤ (raw r)^3/2 := by
    have u : (2:ℝ)*l*S*S ≤ (r:ℝ)*r*r := by exact_mod_cast h.llo
    unfold raw
    field_simp
    linarith only [u]
  have b : (raw (r+1))^3/2 ≤ raw (l+4) := by
    have u : ((↑(r+1):ℝ))^3 ≤ 2*(↑(l+4):ℝ)*S*S := by
      rw [pow_succ,sq];exact_mod_cast h.lhi
    unfold raw
    field_simp
    linarith only [u]
  have u := a.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (raw_nonneg _) h.interval.1 3) (by norm_num))
  have v := (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ((raw_nonneg r).trans h.interval.1) h.interval.2 3) (by norm_num)).trans b
  rw [show raw (l+4) = raw l + 4*tick by rw [raw_add,raw,raw,Nat.cast_ofNat,tick];ring] at v
  rw [show val (B-l) = -raw l by rw [val,Nat.cast_sub h.small,raw];ring,abs_le]
  constructor <;> linarith only [u,v,tick_pos]

theorem OK.quadratic :
    |3*(1/Real.sqrt (val c))^5/8 - val (B+q)| ≤ 4*tick := by
  have hp := sr
  have a : raw q ≤ 3*(raw r)^5/8 := by
    have u : (8:ℝ)*q*S*S*S*S ≤ (3:ℝ)*r*r*r*r*r := by exact_mod_cast h.qlo
    unfold raw
    field_simp
    linarith only [u]
  have b : 3*(raw (r+1))^5/8 ≤ raw (q+4) := by
    have u : 3*(↑(r+1):ℝ)^5 ≤ 8*(↑(q+4):ℝ)*S*S*S*S := by
      rw [show ∀ x : ℝ, 3*x^5=3*x*x*x*x*x by intro x;ring];exact_mod_cast h.qhi
    unfold raw
    field_simp
    linarith only [u]
  have u : raw q ≤ 3*(1/Real.sqrt (val c))^5/8 := by
    exact a.trans (by gcongr; exact raw_nonneg _; exact h.interval.1)
  have v : 3*(1/Real.sqrt (val c))^5/8 ≤ raw (q+4) := by
    apply le_trans _ b
    gcongr
    exact h.interval.2
  rw [show raw (q+4) = raw q + 4*tick by rw [raw_add,raw,raw,Nat.cast_ofNat,tick];ring] at v
  rw [val_offset,abs_le]
  constructor <;> linarith only [u,v,tick_pos]

end Root

end Dyadic

end
end PackingM
