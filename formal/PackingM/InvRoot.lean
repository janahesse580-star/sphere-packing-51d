module

public import PackingM.RootCheck
public import PackingM.Taylor
public import PackingM.Compose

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

def invRoot (a : J) (r : ℕ) :=
  let l := (r ⊠ r ⊠ r) ⊘ (2 ⊠ S ⊠ S)
  let q := (3 ⊠ r ⊠ r ⊠ r ⊠ r ⊠ r) ⊘ (8 ⊠ S ⊠ S ⊠ S ⊠ S)
  a.compose (B ⊞ r) (B ⊟ l) (B ⊞ q) (cube a.radius ⊘ 2 ⊞ 10)
    (Root.check a.c r l q && decide (a.radius ≤ S))

theorem half_add (n : ℕ) :
    raw n/2 + (4*tick+4*tick+tick) ≤ raw (n/2+10) := by
  have hp := sr
  have g : (n:ℝ) ≤ (↑(n/2):ℝ)*2+2 := by exact_mod_cast (by omega : n ≤ n/2*2+2)
  rw [raw_add,raw,raw,raw,Nat.cast_ofNat,tick]
  field_simp
  linarith only [g]

theorem Holds.invRoot {a : J} {p : Point} {x : ℝ} (ha : a.Holds p x)
    (h1 : 1 ≤ x) (r : ℕ) : (a.invRoot r).Holds p (1/Real.sqrt x) := by
  apply ha.compose
  intro ok good
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp good
  have h := Root.checked hc
  have hd := ha.center ok
  have he : |x - val a.c| ≤ 1 := hd.trans
    ((raw_mono (of_decide_eq_true hr)).trans_eq raw_scale)
  have ht := rootTaylor h1 h.center
  have hr' := ht.trans (div_le_div_of_nonneg_right (cube_bound hd) (by norm_num))
  rw [sub_eq_add_neg _ ((1/Real.sqrt (val a.c))^3/2),← neg_div] at hr'
  exact (approx_quad hr' he h.constant h.linear h.quadratic).trans (half_add _)

theorem root_at_one : (one.invRoot S).ok = true := by decide +kernel
theorem root_error : (one.invRoot (S-2)).ok = false := by decide +kernel

end J

end Dyadic

end
end PackingM
