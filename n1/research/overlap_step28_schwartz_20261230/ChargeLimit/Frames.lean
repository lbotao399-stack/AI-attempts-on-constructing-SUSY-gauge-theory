import ChargeLimit.Domain
import ChargeLimit.SpinLaw

/-! The conventions of the target fix the inverse and the two metric
signs. Derive them from the tested Pauli and Minkowski identities. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Physical
namespace Frames

abbrev L := CoreDomain.lorentzEquiv
def event (a : X) (A : Spin) (x : X) := a + L A x

lemma L_apply (A : Spin) (x : X) :
    (L A x).ofLp = lorentz A *ᵥ x.ofLp := rfl

lemma L_col (A : Spin) (i j : Fin 4) :
    L A (EuclideanSpace.single j 1) i = lorentz A i j := by
  change (lorentz A *ᵥ (EuclideanSpace.single j (1:ℝ)).ofLp) i = _
  simp [Matrix.mulVec,dotProduct]

lemma recover (x : Fin 4 → ℝ) (i : Fin 4) :
    Matrix.trace (sigma i * Paper.hat x) = ((metric i * x i : ℝ):ℂ) * 2 := by
  simp [Paper.hat,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_smul,trace_sigma]

lemma hat_injective : Function.Injective Paper.hat := by
  intro x y h
  ext i
  have he := recover x i
  rw [h,recover] at he
  have hm : metric i ≠ 0 := by unfold metric; split <;> norm_num
  exact (mul_left_cancel₀ hm (Complex.ofReal_injective
    (mul_right_cancel₀ (by norm_num : (2:ℂ) ≠ 0) he))).symm

lemma inverse (A : Spin) (x : X) : L A⁻¹ (L A x) = x := by
  have h : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
  apply WithLp.ofLp_injective
  apply hat_injective
  rw [L_apply,L_apply,test_lorentz,test_lorentz]
  have hc : A.valᴴ * (A⁻¹).valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,h,Matrix.conjTranspose_one]
  rw [← Matrix.mul_assoc (A⁻¹).val,← Matrix.mul_assoc (A⁻¹).val,
    h,Matrix.one_mul,Matrix.mul_assoc,hc,Matrix.mul_one]

lemma inverse' (A : Spin) (x : X) : L A (L A⁻¹ x) = x := by
  simpa only [inv_inv] using inverse A⁻¹ x

lemma flip (a : X) (A : Spin) (x : X) :
    event a A (event (back a A) A⁻¹ x) = x := by
  change a + L A (-L A⁻¹ a + L A⁻¹ x) = x
  rw [map_add,map_neg,inverse',inverse',add_neg_cancel_left]

lemma quadratic (A : Spin) (v : X) : lorentzForm (L A v) (L A v) = lorentzForm v v :=
  Paper.test_lorentz_form A v

lemma polarize (x y : X) : lorentzForm (x+y:X) (x+y:X) =
    lorentzForm x x + lorentzForm y y + 2 * lorentzForm x y := by
  unfold lorentzForm
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply]
  ring

lemma bilinear (A : Spin) (x y : X) :
    lorentzForm (L A x) (L A y) = lorentzForm x y := by
  have hb := quadratic A (x+y)
  rw [map_add,polarize,polarize,quadratic,quadratic] at hb
  linarith

lemma signs (A : Spin) (μ ν : Fin 4) :
    metric μ * metric ν * lorentz A μ ν = lorentz A⁻¹ ν μ := by
  have h := bilinear A (EuclideanSpace.single ν 1) (L A⁻¹ (EuclideanSpace.single μ 1))
  rw [inverse'] at h
  have hs : metric μ * lorentz A μ ν = metric ν * lorentz A⁻¹ ν μ := by
    simpa [lorentzForm,L_col,mul_ite] using h
  have hm : metric ν * metric ν = 1 := by unfold metric; split <;> norm_num
  calc
    _ = metric ν * (metric μ * lorentz A μ ν) := by ring
    _ = _ := by rw [hs,← mul_assoc,hm,one_mul]

lemma matrices (A : Spin) : lorentz A⁻¹ * lorentz A = 1 := by
  ext i j
  have h := congrArg (fun x : X => x i) (inverse A (EuclideanSpace.single j 1))
  change (lorentz A⁻¹ *ᵥ (L A (EuclideanSpace.single j 1)).ofLp) i =
    EuclideanSpace.single j (1:ℝ) i at h
  simpa [Matrix.mulVec,dotProduct,L_col,Matrix.mul_apply,
    Matrix.one_apply,eq_comm] using h

end Frames
end ChargeLimit.Physical
