import EnergyPair.Remainder
import XuGap.LocalDamping

/-! A coefficient error in a fixed finite coordinate space has one
bounded linear energy kernel after increasing the damping order.
This holds for the original point fields on every real positive cut. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

theorem local_family (f : D →ₗ[ℂ] V) (m : ℕ) :
    ∃ k ≥ m, ∃ A : D →L[ℂ] H →L[ℂ] H,
      ∀ x c, 0 < c → J.restore k (A x) c = C.full (f x) c := by
  let B := Module.finBasis ℂ D
  obtain ⟨k,hk,T,hT⟩ := C.table_kernel m (fun i => f (B i))
  let A : D →ₗ[ℂ] H →L[ℂ] H := B.constr ℂ T
  refine ⟨k,hk,A.toContinuousLinearMap,fun x c hc => ?_⟩
  change J.restore k (A x) c = _
  rw [← B.sum_repr x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,A,Basis.constr_basis,hT _ _ hc]

theorem local_decay (f : D →ₗ[ℂ] V) (d : ℝ → D) {b δ : ℝ} (hδ : 0 < δ)
    (e : ∀ᶠ t in atTop, ‖d t‖ ≤ b * Real.exp (-δ*t)) :
    CutRemainder C (fun _ _ => 0) (fun t => f (d t)) := by
  obtain ⟨k,_,A,hA⟩ := local_family C f 0
  refine ⟨k,‖A‖*b,δ,hδ,?_⟩
  filter_upwards [e] with t ht
  intro n
  have hc : 0 < (1+(n:ℝ)) := by positivity
  rw [JointSpectrum.dampedCut,MultipletChart.residual,Pi.sub_apply,zero_sub,
    ←hA _ _ hc,map_neg,norm_neg,J.lower_restore _ _ hc,mul_assoc]
  exact (compress_contracts _ _ (J.cut_band _).contraction).trans
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))

variable {K G : ℝ → V} {M : ℝ → ℝ → H →L[ℂ] H}

theorem change_local (h : CutRemainder C M K)
    (e : CutRemainder C (fun _ _ => 0) (fun t => G t - K t)) : CutRemainder C M G := by
  simpa only [add_zero,add_sub_cancel] using EnergyPair.plus C h e

#print axioms XuGap.SelectedSector.local_family
#print axioms XuGap.SelectedSector.local_decay
#print axioms XuGap.SelectedSector.change_local
end XuGap.SelectedSector
