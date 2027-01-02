import BoostField
import TiltedDifference
import FluxUnique

/-! # Comparing the transported cutoff and the Weyl-transformed cutoff -/
namespace Paper
open Matrix Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def QuantumTheory.frameDifference (T : QuantumTheory) (a : Space)
    (A : SpecialLinearGroup (Fin 2) ℂ) (z y : ℂ) (α : Fin 2) (R : ℕ) : T.domain →ₗ[ℂ] T.domain :=
  ∑ β, (A⁻¹).val α β • T.tiltedDifference a A z y β R

namespace IsWightman
variable {T : QuantumTheory} (hw : IsWightman T) (a : Space)
  (A : SpecialLinearGroup (Fin 2) ℂ) (z y : ℂ) (α : Fin 2)
include hw

theorem frame_preimage (χ : T.domain) :
    ∃ ψ : T.domain, T.poincare a A ψ = χ := by
  let b := (lorentzEquiv A).symm (-a)
  have hb : a + WithLp.toLp 2 (lorentz A *ᵥ b.ofLp) = 0 := by
    change a + lorentzEquiv A ((lorentzEquiv A).symm (-a)) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply,add_neg_cancel]
  refine ⟨⟨T.poincare b A⁻¹ χ,hw.poincare_domain b A⁻¹ χ χ.property⟩,?_⟩
  have h := hw.poincare_mul a b A A⁻¹
  rw [mul_inv_cancel,hb,hw.poincare_one] at h
  exact (congrArg (fun U : T.H ≃ₗᵢ[ℂ] T.H => U χ) h).symm

theorem frame_difference_apply (R : ℕ) (ψ χ : T.domain) (he : T.poincare a A ψ = χ) :
    (T.frameDifference a A z y α R χ:T.H) =
    T.poincare a A (T.currentReg z y (chargeSequence R) α ψ) -
      ∑ β, (A⁻¹).val α β • (T.currentReg z y (chargeSequence R) β χ:T.H) := by
  have h := hw.boosted_current a A z y α (chargeSequence R) ψ χ he
  simp only [QuantumTheory.frameDifference,QuantumTheory.tiltedDifference,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Submodule.coe_sub,smul_sub,Finset.sum_sub_distrib,QuantumTheory.currentReg,h]

theorem frame_difference_weak (Q : Fin 2 → T.domain →ₗ[ℂ] T.H)
    (hq : ∀ α (ψ χ : T.domain), Tendsto
      (fun R => ⟪(ψ:T.H),T.currentReg z y (chargeSequence R) α χ⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),Q α χ⟫_ℂ))
    (ψ χ : T.domain) (he : T.poincare a A ψ = χ) (u : T.domain) :
    Tendsto (fun R => ⟪(u:T.H),(T.frameDifference a A z y α R χ:T.H)⟫_ℂ) atTop
      (𝓝 ⟪(u:T.H),T.poincare a A (Q α ψ) - ∑ β, (A⁻¹).val α β • Q β χ⟫_ℂ) := by
  obtain ⟨v,hv⟩ := hw.frame_preimage a A u
  simp_rw [hw.frame_difference_apply a A z y α _ ψ χ he,inner_sub_right,
    inner_sum,inner_smul_right,← hv,LinearIsometryEquiv.inner_map_map]
  refine (hq α v ψ).sub (tendsto_finsetSum _ fun β _ => ?_)
  rw [hv]
  exact (hq β u χ).const_mul _

end IsWightman
end
end Paper
