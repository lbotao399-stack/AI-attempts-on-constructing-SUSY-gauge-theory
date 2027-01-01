import TargetOverlapRow.Backward

/-! The outgoing derivative plus the incoming color sum, before rescaling the generator. -/

namespace TargetOverlapRow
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
variable (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def both (U : GaugeField (N * 2)) : Grassmann N :=
  signedPair (x,μ) a (x,r,a) y ρ σ t U + ∑ b, turnColor x μ a b U •
    signedPair (previous x μ) b (x,r,a) y ρ σ t U

def siteValue (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℂ :=
  nativeDensity β c (both x μ a r y ρ σ t U) U / vacuumZ N β c

theorem as_sum (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    siteValue x μ a r y ρ σ t β c U =
      signedValue (x,μ) a (x,r,a) y ρ σ t β c U +
        ∑ b, turnColor x μ a b U * signedValue (previous x μ) b (x,r,a) y ρ σ t β c U := by
  simp only [siteValue, both, signedValue, nativeDensity, mul_add, Finset.mul_sum,
    mul_smul_comm, map_add, map_sum, map_smul, smul_eq_mul, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem site_measured (β : ℝ) (hc : IsCutoff c) :
    AEStronglyMeasurable (siteValue x μ a r y ρ σ t β c) (gaugeMeasure (N*2)) := by
  have f := funext (as_sum x μ a r y ρ σ t β c)
  rw [f]
  exact (signed_measured _ _ _ _ _ _ _ _ hc).add (Finset.aestronglyMeasurable_fun_sum _
    (fun b _ => (continuous_color x μ a b).aestronglyMeasurable.mul
      (signed_measured _ _ _ _ _ _ _ _ hc)))

theorem site_major (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : 1 + m * 2 < separation y x) (U : GaugeField (N*2)) :
    ‖siteValue x μ a r y ρ σ t β c U‖ ≤
      (1 + √3) * (amplitude * rate^m * √3) * major β c U := by
  rw [as_sum, mul_assoc (1 + _), add_mul, one_mul]
  refine (norm_add_le _ _).trans <| add_le_add
    (signed_major _ _ _ _ _ _ _ β hc s m (outgoing μ d) U) ?_
  have z := amp_pos
  have q := rate_pos
  have w : 0 ≤ major β c U := Real.sqrt_nonneg _
  refine (norm_sum_le _ _).trans <| le_trans ?_
    (mul_le_mul_of_nonneg_right (colors x μ a U) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (signed_major _ _ _ _ _ _ _ β hc s m (incoming μ d) U) (norm_nonneg _)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.both
#print axioms TargetOverlapRow.siteValue
#print axioms TargetOverlapRow.as_sum
#print axioms TargetOverlapRow.site_measured
#print axioms TargetOverlapRow.site_major
