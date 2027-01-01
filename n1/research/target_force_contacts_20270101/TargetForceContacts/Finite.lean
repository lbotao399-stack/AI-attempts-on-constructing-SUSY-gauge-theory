import TargetForceContacts.Combined

/-! Absolute integrability at each cutoff does not require an index assumption or a selected schedule. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
variable (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

theorem single_integrable (e : Paper.Lattice N × Fin 4) (b₀ : Fin 3) (i : Component N)
    (β : ℝ) (hc : IsCutoff c) :
    Integrable (signedValue e b₀ i y ρ σ t β c) (gaugeMeasure (N*2)) := by
  let b := letter y ρ σ t
  let R := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have u : signedValue e b₀ i y ρ σ t β c = fun U =>
      ∑ k, R.indicator (fun Z => follow e b₀ b Z k) U * raw β c U i k := by
    funext U
    rw [payment e b₀ i y ρ σ t β hc]
    by_cases hw : wilsonWeight β c U = 0
    · simp [TargetMassCoefficients.raw_apply, nativeDensity, hw]
    have hr : U ∈ R := (wilsonFamily N β hc).regular U hw
    simp only [Set.indicator_of_mem hr, b]
  rw [u]
  refine integrable_finsetSum _ fun k _ => ?_
  have v := strike_continuous e b₀ i b
    (fun l => (continuous_letter y ρ σ t l).continuousOn) i k
  simp only [strike, Matrix.of_apply] at v
  obtain ⟨hm,B,hB⟩ := mask_measurable v
  refine Integrable.bdd_mul (c := B) ?_ hm.aestronglyMeasurable (ae_of_all _ hB)
  simp_rw [TargetMassCoefficients.raw_apply]
  exact (nativeDensity_integrable N β c hc _).div_const _

theorem both_integrable (β : ℝ) (hc : IsCutoff c) :
    Integrable (law β c (both x μ a r y ρ σ t)) (gaugeMeasure (N*2)) := by
  change Integrable (siteValue x μ a r y ρ σ t β c) _
  simp_rw [show siteValue x μ a r y ρ σ t β c =
    fun U => signedValue (x,μ) a (x,r,a) y ρ σ t β c U +
      ∑ b, turnColor x μ a b U * signedValue (previous x μ) b (x,r,a) y ρ σ t β c U
        from funext (as_sum x μ a r y ρ σ t β c)]
  refine (single_integrable y ρ σ t _ _ _ β hc).add (integrable_finsetSum _ fun b _ => ?_)
  have h := continuous_color x μ a b
  obtain ⟨B,hB⟩ := continuous_bounded h
  exact (single_integrable y ρ σ t _ _ _ β hc).bdd_mul h.aestronglyMeasurable
    (ae_of_all _ hB)

end
end TargetForceContacts

#print axioms TargetForceContacts.single_integrable
#print axioms TargetForceContacts.both_integrable
