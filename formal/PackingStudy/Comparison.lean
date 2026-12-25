module

public import PackingM.Endpoints

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

namespace Review

def grid (k : ℕ) : ℝ := (k:ℝ) / ((10^45:ℕ):ℝ)
def percentage (k : ℕ) : ℝ := k / 10^8
def dropPct (x y : ℝ) : ℝ := 100 * (1-x/y)

/-- The interval brackets a certificate objective. The bound on the
packing constant uses the upper side only. -/
structure Price (n : ℕ) (v : ℝ) (k : ℕ) : Prop where
  valid : SpherePackingConstant n ≤ ENNReal.ofReal v
  lower : grid k < v
  upper : v < grid (k+1)

theorem Price.positive {n : ℕ} {v : ℝ} {k : ℕ} (h : Price n v k) : 0 < v := by
  have h₀ : 0 ≤ grid k := by unfold grid; positivity
  exact h₀.trans_lt h.lower

/-- U is the upper grid point for the new objective, L the lower grid
point for the rigorous reference, C a possibly smaller comparison point.
The gaps A and B are integers on the same grid. The ticks P are in
hundred-millionths of a percent. -/
structure Comparison (n : ℕ) (x y : ℝ) (U L C A B P : ℕ) : Prop where
  left : Price n x (U-1)
  right : Price n y L
  nominal : grid C ≤ grid L
  exactGap : grid L - grid U = grid A
  safeGap : grid C - grid U = grid B
  gapPos : 0 < grid B
  separation : grid A < y-x
  decrease : x < y
  conservative : percentage P < dropPct (grid U) (grid C)
  lower : percentage P < dropPct x y
  upper : dropPct x y < percentage (P+1)

theorem drop_bound {x y a b : ℝ} (hp : 0 ≤ x) (hb : 0 < b) (h : x < a) (k : b ≤ y) :
    dropPct a b < dropPct x y := by
  unfold dropPct
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact sub_lt_sub_left
    ((div_le_div_of_nonneg_left hp hb k).trans_lt (div_lt_div_of_pos_right h hb)) _

theorem certify {n U L C A B P : ℕ} {x y : ℝ}
    (hx : Price n x (U-1)) (hy : Price n y L)
    (hp : 0 < U) (hc : 0 < grid C) (hl : grid C ≤ grid L)
    (ha : grid L - grid U = grid A) (hb : grid C - grid U = grid B) (hb' : 0 < grid B)
    (hm : percentage P < dropPct (grid U) (grid C))
    (hz : dropPct (grid (U-1)) (grid (L+1)) < percentage (P+1)) :
    Comparison n x y U L C A B P := by
  have hx' := hx.upper
  rw [Nat.sub_add_cancel hp] at hx'
  have hy' := hy.lower
  refine ⟨hx,hy,hl,ha,hb,hb',?_,?_,hm,?_,?_⟩
  · rw [← ha]
    exact sub_lt_sub hy' hx'
  · linarith only [hl,hb,hb',hx',hy']
  · exact hm.trans (drop_bound hx.positive.le hc hx' (hl.trans hy'.le))
  · have h₀ : 0 ≤ grid (U-1) := by unfold grid; positivity
    exact (drop_bound h₀ hy.positive hx.lower hy.upper.le).trans hz

#print axioms certify

end Review

end
end PackingStudy
