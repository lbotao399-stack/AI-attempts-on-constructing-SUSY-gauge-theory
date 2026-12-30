import ThtSpan
import ThtJump

/-!
# Strong decay on the closed span of translation differences
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : PoincareRep H} {κ : ℝ → Test}

theorem jumps_zero (sp : U.SpectrumIn forwardCone) (hk : Recon.IsHeat κ)
    {v : H} (hv : v ∈ jumps U) :
    Tendsto (fun t => Band.smear U (κ t) v) atTop (𝓝 0) := by
  unfold jumps at hv
  induction hv using Submodule.span_induction with
  | mem w h => obtain ⟨a,z,rfl⟩ := h; exact jump_zero sp hk a z
  | zero => simp
  | add a b _ _ ha hb => simpa using ha.add hb
  | smul c a _ ha => simpa using ha.const_smul c

theorem closure_zero (sp : U.SpectrumIn forwardCone) (hk : Recon.IsHeat κ)
    {v : H} (hv : v ∈ closure (jumps U : Set H)) :
    Tendsto (fun t => Band.smear U (κ t) v) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨w,hw,h⟩ := Metric.mem_closure_iff.mp hv (r / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (jumps_zero sp hk hw) (r / 2)
    (by positivity),eventually_gt_atTop 0] with t h1 ht
  obtain ⟨β,hβ,hκ⟩ := hk
  have a := (Recon.damping H U sp β κ hβ hκ).1 t ht (v - w)
  rw [map_sub,← dist_eq_norm,← dist_eq_norm] at a
  exact (dist_triangle _ (Band.smear U (κ t) w) _).trans_lt (by linarith)

#print axioms HeatLimit.jumps_zero
#print axioms HeatLimit.closure_zero
end HeatLimit
