import SoftRank.Aperture
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity in the sea mass of the original measure of any fixed spectral event. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology

theorem joint_majorana :
    Continuous (fun x : ℝ × Config n => majoranaExtension x.2 x.1) := by
  unfold majoranaExtension
  exact continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).smul
    continuous_const |>.add
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).smul
      (continuous_const.smul (continuous_const.add (continuous_const.mul
        (polarityExtension_continuous.comp (wilsonH_continuous.comp continuous_snd)))))))

theorem joint_density (β : ℝ) (p : ℕ) (t : ℝ) :
    Continuous (fun x : ℝ × Config n => density β x.1 p t x.2) := by
  let A := fun x : ℝ × Config n => orderedMatrix (majoranaExtension x.2 x.1)
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun x : ℝ × Config n =>
      majoranaExtension x.2 x.1 ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp joint_majorana)
  have e : (fun x : ℝ × Config n => density β x.1 p t x.2) =
      fun x => gaugeDensity β x.2 * pressure (A x) p t := by
    funext x
    by_cases h : gaugeDensity β x.2 = 0
    · simp [density,h]
    simp only [density,kernel,A,majoranaExtension_eq_actual β _ _ (actual_slack_admitted β _ h)]
  rw [e]
  exact ((gaugeDensity_continuous _).comp continuous_snd).mul (pressure_continuous ha p t)

theorem event_continuous (β : ℝ) (p : ℕ) (V : Set (Config n)) :
    Continuous fun m : ℝ => ∫ U in V, density β m p 0 U ∂linkMeasure n := by
  letI := links_probability n
  have h := continuous_parametric_integral_of_continuous
    (μ:=(linkMeasure n).restrict V) (f:=fun m U => density β m p 0 U)
    (joint_density β p 0) isCompact_univ
  simpa using h

theorem partition_continuous (β : ℝ) (p : ℕ) :
    Continuous fun m : ℝ => comparison β m p 0 n := by
  simpa [comparison] using event_continuous β p (Set.univ : Set (Config n))

theorem massless_event (ε : ℝ) (he : 0 < ε)
    (h : ∀ m, 0 < m → m ≤ ε →
      c * comparison β m p 0 n ≤ ∫ U in V, density β m p 0 U ∂linkMeasure n) :
    c * comparison β 0 p 0 n ≤ ∫ U in V, density β 0 p 0 U ∂linkMeasure n := by
  apply le_of_tendsto_of_tendsto
    ((continuous_const (y:=c) |>.mul (partition_continuous (n:=n) β p)).continuousWithinAt
       (x:=0) (s:=Set.Ioi 0))
    ((event_continuous β p V).continuousWithinAt (x:=0) (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
    with m hm hl
  exact h m hm (le_of_lt hl)

#print axioms SoftRank.joint_majorana
#print axioms SoftRank.joint_density
#print axioms SoftRank.event_continuous
#print axioms SoftRank.partition_continuous
#print axioms SoftRank.massless_event

end SoftRank
end
