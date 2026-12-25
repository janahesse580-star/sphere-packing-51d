module

public import PackingM.Rational

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

open scoped Real ENNReal

namespace Input.Checks

open PosRat Certificate
variable {D : Input} {d : ℕ} (h : Checks d D)

/-- The lower endpoint belongs to the certificate objective only. -/
structure Encloses (V : ℝ) (n : ℕ) (lo hi : PosRat) : Prop where
  lower : lo.val < V
  upper : V < hi.val
  valid : SpherePackingConstant n ≤ ENNReal.ofReal V

theorem Encloses.strict {y : ℝ} {n : ℕ} {lo hi : PosRat}
    (e : Encloses y n lo hi) : SpherePackingConstant n < hi.enn := by
  rw [← hi.enn_eq]
  exact e.valid.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hi.pos).mpr e.upper)

theorem even {k : ℕ} (hd : d = 2*k) (lo hi : PosRat)
    (a : lo.below (D.evenQ k)) (b : (D.evenQ k).below hi) :
    Encloses (evenValue h.cert.ratio h.cert.a k) d lo hi := by
  have ha := PosRat.lt a
  have hb := PosRat.lt b
  rw [even_val,← h.ratio_eq] at ha hb
  exact ⟨ha,hb,h.cert.even_bound hd⟩

theorem odd {k : ℕ} (hd : d = 2*k+1) (lo hi : PosRat)
    (a : ((lo.pow 2).mul upperPi).below (D.oddQ d k))
    (b : (D.oddQ d k).below ((hi.pow 2).mul lowerPi)) :
    Encloses (h.cert.oddValue k) d lo hi := by
  have ha := PosRat.lt a
  have hb := PosRat.lt b
  rw [odd_val,← h.ratio_eq,value_mul,value_pow,upperPi_val] at ha
  rw [odd_val,← h.ratio_eq,value_mul,value_pow,lowerPi_val] at hb
  exact ⟨h.cert.odd_lower hd lo.pos ha,h.cert.odd_upper hd hi.pos hb,h.cert.odd_bound hd⟩

end Input.Checks

end
end PackingM
