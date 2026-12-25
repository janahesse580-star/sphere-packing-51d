module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

namespace RapidDecay
open scoped ContDiff SchwartzMap
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Rapid (f : V → F) (n : ℕ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ x, (1+‖x‖)^k * ‖iteratedFDeriv ℝ n f x‖ ≤ C

theorem rapid_smul {n : ℕ} {f : V → ℝ} {g : V → F} (hf : ContDiff ℝ ∞ f)
    (hg : g.HasTemperateGrowth) (ih : ∀ i, i ≤ n → Rapid f i) :
    Rapid (fun x => f x • g x) n := by
  intro k
  have hb (i : ℕ) : ∃ C : ℝ, ∀ x, i ≤ n →
      (1+‖x‖)^k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n-i) g x‖) ≤ C := by
    by_cases hi : i ≤ n
    · obtain ⟨m,A,hA⟩ := hg.2 (n-i)
      obtain ⟨B,hB⟩ := ih i hi (k+m)
      refine ⟨(n.choose i : ℝ)*|A| * B,fun x _ => ?_⟩
      have hh := (hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      calc
        _ ≤ (1+‖x‖)^k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
              (|A| * (1+‖x‖)^m)) := by gcongr
        _ = (n.choose i : ℝ)*|A| * ((1+‖x‖)^(k+m)*‖iteratedFDeriv ℝ i f x‖) := by
          rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hB x) (by positivity)
    · exact ⟨0,fun _ h => (hi h).elim⟩
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (n+1), C i,fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_smul_le hf hg.1 x (n:=n) (by simp)) (by positivity : 0 ≤ (1+‖x‖)^k)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hC i x (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- A rapidly decaying scalar with logarithmic derivative of temperate growth. -/
theorem all {f : V → ℝ} {g : V → (V →L[ℝ] ℝ)} (hf : ContDiff ℝ ∞ f)
    (h0 : Rapid f 0) (hg : g.HasTemperateGrowth)
    (hd : fderiv ℝ f = fun x => f x • g x) (n : ℕ) : Rapid f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      intro k
      obtain ⟨C,hC⟩ := rapid_smul (n:=m) hf hg (fun i hi => ih i (by omega)) k
      refine ⟨C, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv,hd]
      exact hC x

def toSchwartz (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (h : ∀ n, Rapid f n) : 𝓢(V,ℝ) where
  toFun := f
  smooth' := hf
  decay' k n := by
    obtain ⟨C,hC⟩ := h n k
    refine ⟨C,fun x => (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hC x)⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

end RapidDecay

end
end PackingBase
