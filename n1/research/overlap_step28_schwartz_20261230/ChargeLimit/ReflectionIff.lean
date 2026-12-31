import ChargeLimit.BoundaryPositivity
import ChargeLimit.ReflectedWaves
import ChargeLimit.PositiveForm

/-! Equivalence under the numerical envelope alone, before any
locality, covariance, spectral Hilbert space or vacuum assumption. -/
noncomputable section
open Paper Filter
open scoped Topology ComplexOrder
namespace ChargeLimit.Reflection
open Physical Ordered GNS Reconstruction
variable {D : Data}

theorem reflection_iff (hd : Envelope D) :
    ReflectionPositive D ↔ Positive (entry D.moment) := by
  refine ⟨fun hp => hp.boundary hd,?_⟩
  intro hp ι s u a hu
  have ht : Tendsto (fun n => form s (fun i => waveWord n (u i)) a (entry D.moment)) atTop
      (𝓝 (form s u a (osEntry D))) := by
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    exact (osEntry_limit hd (hu i hi).bands (hu j hj).bands
      ((hu i hi).apart (hu j hj))).const_mul _
  exact ge_of_tendsto ht (Eventually.of_forall fun _ => form_positive hp _ _ _)

end ChargeLimit.Reflection
