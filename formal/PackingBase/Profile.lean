module

public import PackingBase.Cosine

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

/-- Compact radial weight. -/
def profile (R : ℝ) (p : ℕ) (a : ℝ) : ℝ := (max (R-a) 0/(R-1))^p

variable {R X : ℝ} {p : ℕ}

theorem profile_nonneg (hr : 1 < R) (p : ℕ) (a : ℝ) : 0 ≤ profile R p a :=
  pow_nonneg (div_nonneg (le_max_right _ _) (sub_nonneg.mpr hr.le)) _

theorem profile_active (p : ℕ) (ha : X ≤ R) :
    profile R p X = ((R-X)/(R-1))^p := by
  simp only [profile, max_eq_left (sub_nonneg.mpr ha)]

theorem profile_pos (hr : 1 < R) (p : ℕ) (ha : X < R) : 0 < profile R p X := by
  rw [profile_active p ha.le]
  exact pow_pos (div_pos (sub_pos.mpr ha) (sub_pos.mpr hr)) _

theorem profile_zero (hp : 0 < p) (ha : R ≤ X) : profile R p X = 0 := by
  simp [profile, max_eq_right (sub_nonpos.mpr ha), zero_pow hp.ne']

end
end PackingBase
