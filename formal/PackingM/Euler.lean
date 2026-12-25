module

public import PackingM.Chain
public import PackingM.Certificate

@[expose] public section

set_option autoImplicit false
namespace PackingM
noncomputable section

open PackingBase

namespace Certificate
variable {d : ℕ}
local notation "E" => Space d

open scoped SchwartzMap FourierTransform ContDiff Real
local notation "Test" => 𝓢(E,ℂ)

open SchwartzMap LineDeriv
open scoped RealInnerProductSpace


def e (i : Fin d) : E := EuclideanSpace.single i 1

def coord (v : E) (f : Test) : Test :=
  smulLeftCLM ℂ (inner ℝ · v) f

theorem coord_apply (i : Fin d) (f : Test) (x : E) :
    coord (e i) f x = (x i : ℂ) * f x := by
  unfold coord
  have h : (inner ℝ · (e i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (e i)).hasTemperateGrowth
  rw [smulLeftCLM_apply_apply h,Complex.real_smul]
  simp [e,EuclideanSpace.inner_single_right]

theorem fourier_coord_deriv (v : E) (f : Test) :
    𝓕 (coord v (∂_{v} f)) = -(∂_{v} (coord v (𝓕 f))) := by
  have h := lineDerivOp_fourier_eq (∂_{v} f) v
  rw [fourier_lineDerivOp_eq,lineDerivOp_smul,FourierTransform.fourier_smul,neg_smul] at h
  have he : 2 * (π:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply smul_right_injective (𝓢(E,ℂ)) he
  simp only [smul_neg,coord]
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

def euler (f : Test) : Test :=
  ∑ i : Fin d, coord (e i) (∂_{e i} f)

theorem coord_product (i : Fin d) (f : Test) (x : E) :
    (∂_{e i} (coord (e i) f)) x = f x + coord (e i) (∂_{e i} f) x := by
  have hc : HasDerivAt (fun u : ℝ => ((x + u • e i) i : ℂ)) 1 0 := by
    have h : HasDerivAt (fun u : ℝ => (x + u • e i) i) 1 0 := by
      simpa [e] using (hasDerivAt_id' (0:ℝ)).const_add (x i)
    simpa using h.ofReal_comp
  have hd : HasDerivAt (fun u : ℝ => f (x + u • e i)) ((∂_{e i} f) x) 0 := by
    rw [lineDerivOp_apply_eq_fderiv]
    exact (f.differentiable x).hasFDerivAt.hasLineDerivAt _
  rw [lineDerivOp_apply,lineDeriv]
  simp only [coord_apply]
  simpa using (hc.fun_mul hd).deriv

theorem fourier_euler (f : Test) (x : E) :
    (𝓕 (euler f)) x = -((d:ℂ) * (𝓕 f) x + euler (𝓕 f) x) := by
  unfold euler
  simp only [FourierTransform.fourier_sum,fourier_coord_deriv,sum_apply,
    neg_apply,coord_product,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Certificate

end
end PackingM
