import SparseRunning.Compress
import SparseRunning.Factor

/-! Every right-invariant operator span bounds the number of samples. No symmetry assumption on the observed vector or on the readout is needed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (U : Submodule ℂ (V →L[ℂ] V))

def unitValue (u : (1 : V →L[ℂ] V) ∈ U) : (U →L[ℂ] ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := U →L[ℂ] ℂ) (F' := ℂ)
    { toFun := fun f => f ⟨1,u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem read_id (u : (1 : V →L[ℂ] V) ∈ U) (ℓ : V →L[ℂ] ℂ) (v : V) :
    ℓ v = unitValue U u (read U ℓ v) := rfl

theorem by_span (u : (1 : V →L[ℂ] V) ∈ U)
    (M : V →L[ℂ] V) (invar : ∀ A ∈ U, A * M ∈ U) (ℓ : V →L[ℂ] ℂ) {F E : ℝ → V}
    {h γ C : ℝ} (p : 0 < h) (g : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ)
    (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    {d : ℕ} (hd : Module.finrank ℂ U ≤ d)
    (test : TraceTest d (fun m => ℓ (F (radius h m)))) : False := by
  exact factor (W := U →L[ℂ] ℂ) (F := F) (E := E) (d := d) (h := h) (γ := γ) (C := C) M ℓ (compressed U M invar) (unitValue U u) (read U ℓ)
    (eq_motion U M invar ℓ) (read_id U u ℓ) p g hE hF ((rank_dual U).le.trans hd) test

end SparseRunning

#print axioms SparseRunning.read_id
#print axioms SparseRunning.by_span
