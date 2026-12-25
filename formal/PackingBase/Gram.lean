module

public import PackingBase.Cosine
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false
namespace PackingBase
noncomputable section

/-! Finite feature kernels. To apply the same functional to both arguments
we extend differentiation at zero to the algebraic vector space of all
line functions. Its value at a nondifferentiable function is immaterial. -/
namespace Harmonic

def diffSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | DifferentiableAt ℝ f 0}
  zero_mem' := differentiableAt_const _
  add_mem' := fun {_ _} h k => DifferentiableAt.add h k
  smul_mem' := fun c _ h => DifferentiableAt.const_smul h c

def diffLocal : diffSpace →ₗ[ℝ] ℝ where
  toFun f := deriv f.val 0
  map_add' f g := deriv_add (f.property : DifferentiableAt ℝ f.val 0) g.property
  map_smul' c f := deriv_const_smul c (f.property : DifferentiableAt ℝ f.val 0)

def diff : (ℝ → ℝ) →ₗ[ℝ] ℝ := Classical.choose diffLocal.exists_extend

theorem diff_of_hasDerivAt {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) : diff f = v := by
  have hh : diff.comp diffSpace.subtype = diffLocal := Classical.choose_spec diffLocal.exists_extend
  exact (LinearMap.congr_fun hh ⟨f,h.differentiableAt⟩).trans h.deriv

variable {E : Type}

/-- A finite feature representation. The feature functions may be arbitrary. -/
def Gram (K : E → E → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F : I → E → ℝ), ∀ x y, K x y = ∑ i, F i x * F i y

theorem Gram.one : Gram (fun _ _ : E => (1 : ℝ)) := by
  exact ⟨Unit,inferInstance,fun _ _ => 1,by simp⟩

/-- Apply two algebraic linear functionals to a kernel. -/
def both (L M : (E → ℝ) →ₗ[ℝ] ℝ) (K : E → E → ℝ) : ℝ :=
  L (fun x => M (K x))

theorem both_add (L M : (E → ℝ) →ₗ[ℝ] ℝ) (K H : E → E → ℝ) :
    both L M (fun x y => K x y + H x y) = both L M K + both L M H := by
  unfold both
  change L (fun x => M (K x + H x)) = _
  simp only [map_add]
  exact L.map_add _ _

theorem both_mul (L M : (E → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (K : E → E → ℝ) :
    both L M (fun x y => a*K x y) = a * both L M K := by
  unfold both
  change L (fun x => M (a • K x)) = _
  simp only [map_smul]
  exact L.map_smul a _

theorem both_gram_aux {I : Type} [Fintype I] (F : I → E → ℝ)
    (L : (E → ℝ) →ₗ[ℝ] ℝ) (x : E) :
    L (fun y => ∑ i, F i x * F i y) = ∑ i, F i x * L (F i) := by
  have h : (fun y => ∑ i, F i x * F i y) = ∑ i, F i x • F i := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem both_gram {I : Type} [Fintype I] (F : I → E → ℝ)
    (L M : (E → ℝ) →ₗ[ℝ] ℝ) :
    both L M (fun x y => ∑ i, F i x * F i y) = ∑ i, L (F i) * M (F i) := by
  unfold both
  simp only [both_gram_aux]
  have h : (fun x => ∑ i, F i x * M (F i)) = ∑ i, M (F i) • F i := by
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem Gram.lift {K : E → E → ℝ} (h : Gram K) {J : Type} [Fintype J]
    (L : J → E → (E → ℝ) →ₗ[ℝ] ℝ) :
    Gram (fun x y => ∑ j, both (L j x) (L j y) K) := by
  obtain ⟨I,inst,F,hF⟩ := h
  have he : K = fun x y => ∑ i, F i x * F i y := funext fun x => funext (hF x)
  subst K
  refine ⟨J × I,inferInstance,fun p x => L p.1 x (F p.2),?_⟩
  intro x y
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => both_gram F _ _

end Harmonic

end
end PackingBase
