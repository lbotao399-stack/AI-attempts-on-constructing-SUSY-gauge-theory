import WilsonMoment.Product

/-! The regional exponential test is continuous on the complete coarse torus and integrable against the normalized density, for every fixed finite parameter. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851
open BlockNoise (law weight normalizer)
open MeasureTheory Filter
open PhysicalComparison (fluctuation)
open scoped Classical
variable (β κ : ℝ) {m : ℕ} (Q : Config m) (s : Finset (Link m)) (a : ℝ)
open PatchGap (Plaquette)
open PhysicalComparison (energy bonds)
variable (region : Finset (Plaquette m))

theorem compact_int {f : Config m → ℝ} (hf : Continuous f) : Integrable f (linkMeasure m) := by
  haveI := BlockNoise.finite m
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem noise_cont : Continuous (fun V => fluctuation V Q s) := by
  unfold fluctuation TreeSlice.noise
  exact continuous_finsetSum _ fun e _ => (chordContinuous.comp
    ((continuous_apply e).mul (continuous_const (y:=(Q e)⁻¹)))).pow 2

variable [NeZero m]

theorem energy_cont : Continuous (fun V => energy V region) := by
  unfold energy TreeSlice.curvature AxialCopies.face
  refine continuous_finsetSum _ fun q _ => ?_
  let h (i j) := (continuous_apply (A:=fun _ : Link m => SU2) (q.1,i)).mul
    (continuous_apply (advance q.1 i,j))
  exact (chordContinuous.comp ((h q.2.val.1 q.2.val.2).mul (h q.2.val.2 q.2.val.1).inv)).pow 2

def test (r : ℝ) (region : Finset (Plaquette m)) (V : Config m) :=
  Real.exp (r * energy V region)

theorem test_cont : Continuous (test a region) :=
  (continuous_const.mul (energy_cont region)).rexp

theorem nn (V : Config m) : 0 ≤ energy V region := Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.compact_int
#print axioms XuGap.WilsonMoment.noise_cont
#print axioms XuGap.WilsonMoment.energy_cont
#print axioms XuGap.WilsonMoment.test
#print axioms XuGap.WilsonMoment.test_cont
#print axioms XuGap.WilsonMoment.nn
