module

public import PackingStudy.Annulus

@[expose] public section

set_option autoImplicit false
namespace PackingStudy
noncomputable section

open PackingBase PackingM

namespace Annulus

/-- The argument X is a times squared distance. The bound applies in
all subspaces, without a choice of embedding. -/
structure Covered (d : ℕ) (a : ℝ) (F : ℝ → ℝ) (l e : ℝ) : Prop where
  beyond : ∀ x, l ≤ x → 16*a ≤ x → F x ≤ 0
  total : ∀ {n : ℕ}, 0 < n → n ≤ d → ∀ {I : Type} (w : Finset I) (z : I → Space n),
    (∀ i ∈ w, 1 ≤ ‖z i‖) → (∀ i ∈ w, ∀ j ∈ w, i ≠ j → 1 ≤ ‖z i - z j‖) →
    (∀ i ∈ w, l ≤ a*‖z i‖^2) → (∑ i ∈ w, F (a*‖z i‖^2)) ≤ e

namespace Covered
variable {d c : ℕ} {a l r e u : ℝ} {F : ℝ → ℝ}

theorem finish (h : ∀ x, l ≤ x → F x ≤ 0) : Covered d a F l 0 := by
  refine ⟨fun x hx _ => h x hx,?_⟩
  intro n hn hd I w z hz hp hb
  exact Finset.sum_nonpos fun i hi => h _ (hb i hi)

/-- Split strictly below r. Equality is always assigned to the next
interval. The check on the left is on a closed interval. -/
theorem merge (tail : Covered d a F r e)
    (hout : ∀ x, l ≤ x → x ≤ r → 16*a ≤ x → F x ≤ 0)
    (h : ∀ {n : ℕ}, 0 < n → n ≤ d → ∀ {I : Type} (w : Finset I) (z : I → Space n),
      (∀ i ∈ w, 1 ≤ ‖z i‖) → (∀ i ∈ w, ∀ j ∈ w, i ≠ j → 1 ≤ ‖z i - z j‖) →
      (∀ i ∈ w, l ≤ a*‖z i‖^2 ∧ a*‖z i‖^2 ≤ r) →
      (∑ i ∈ w, F (a*‖z i‖^2)) ≤ u) :
    Covered d a F l (u+e) := by
  classical
  constructor
  · intro x hl hx
    rcases le_total r x with he | he
    · exact tail.beyond x he hx
    · exact hout x hl he hx
  intro n hn hd I w z hz hp hb
  let p := fun i => a*‖z i‖^2 < r
  rw [← Finset.sum_filter_add_sum_filter_not w p]
  apply add_le_add
  · have ha := Finset.filter_subset p w
    apply h hn hd _ z (fun i hi => hz i (ha hi)) (fun i hi j hj => hp i (ha hi) j (ha hj))
    intro i hi
    exact ⟨hb i (ha hi),le_of_lt (Finset.mem_filter.mp hi).2⟩
  · have ha := Finset.filter_subset (fun i => ¬p i) w
    apply tail.total hn hd _ z (fun i hi => hz i (ha hi)) (fun i hi j hj => hp i (ha hi) j (ha hj))
    intro i hi
    exact le_of_not_gt (Finset.mem_filter.mp hi).2

theorem free (tail : Covered d a F r e)
    (hs : ∀ x, l ≤ x → x ≤ r → F x ≤ 0) : Covered d a F l e := by
  rw [← zero_add e]
  refine tail.merge (fun x hl hr _ => hs x hl hr) ?_
  intro n hn hd I w z hz hp hb
  exact Finset.sum_nonpos fun i hi => hs _ (hb i hi).1 (hb i hi).2

theorem paid (tail : Covered d a F r e) (ha : 0 < a) (hr : 0 < r)
    (hw : r-l ≤ a) (ht : r < 16*a) (hu : 0 ≤ u)
    (h : CodeBound d (1-a/(2*r)) c)
    (hs : ∀ x, l ≤ x → x ≤ r → F x ≤ u) : Covered d a F l (c*u+e) := by
  refine tail.merge (fun x _ hr' hx => ((hr'.trans_lt ht).not_ge hx).elim) ?_
  intro n hn hd I w z hz hp hb
  have hb' := count h hd hn ha hr hw w z hz hp hb
  calc
    _ ≤ ∑ _i ∈ w, u := Finset.sum_le_sum fun i hi => hs _ (hb i hi).1 (hb i hi).2
    _ = (w.card:ℝ)*u := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb') hu

end Covered

abbrev Fees := List (ℕ × PosRat)
def amount : Fees → ℝ
  | [] => 0
  | (c,q)::t => (c:ℝ)*q.val + amount t

def numDen : Fees → ℕ × ℕ
  | [] => (0,1)
  | (c,q)::t =>
    let u := numDen t
    (c*q.n*u.2 + q.d*u.1,q.d*u.2)

theorem total_value (f : Fees) :
    0 < (numDen f).2 ∧ amount f = ((numDen f).1:ℝ) / (numDen f).2 := by
  induction f with
  | nil => simp [amount,numDen]
  | cons q t ih =>
    obtain ⟨c,q⟩ := q
    simp only [amount,numDen,ih.2,PosRat.val]
    have hn : 0 < ((numDen t).2:ℝ) := Nat.cast_pos.mpr ih.1
    have hd : 0 < (q.d:ℝ) := Nat.cast_pos.mpr q.ok.2
    refine ⟨Nat.mul_pos q.ok.2 ih.1,?_⟩
    push_cast
    field_simp


theorem exact_fee (f : Fees) (E : PosRat)
    (h : (numDen f).1*E.d = E.n*(numDen f).2) : amount f = E.val := by
  obtain ⟨hp,he⟩ := total_value f
  rw [he,PosRat.val,div_eq_div_iff (Nat.cast_pos.mpr hp).ne' (Nat.cast_pos.mpr E.ok.2).ne']
  exact_mod_cast h

end Annulus

end
end PackingStudy
