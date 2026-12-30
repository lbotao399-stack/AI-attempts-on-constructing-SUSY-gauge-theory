import SeaEndpoint.AbsTest

/-! The exact Haar constant follows directly from the original right action and the continuous derivative at zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)
variable (i : Fin 4)

theorem abs_moment : firstAbs a b = 1 / 2 := by
  have e := by_parts a b trial_deriv slope_cont
  simp_rw [trial_eval] at e
  rw [integral_sub ((cont_int (channel_cont a b).abs).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at e
  unfold firstAbs
  linarith

include hs in
theorem price_half (hne : x ≠ y) {m : MeasurableSpace (Field s × ℝ)}
    (hm : m ≤ reports p) (hk : Measurable[m] (signTag p a b)) :
    let f := readRow s (x,i,a)
    let g := pairedFamily s (incoming p i b)
    best s f g m = budget s f / 2 ∧
    IsGreatest (positive_scores s f g m) (budget s f / 4) := by
  have e := optimal_between hs p a b i hne hm hk
  dsimp only at e ⊢
  rw [abs_moment,show ∀ r : ℝ, 1/2 * r = r/2 from fun _ => by ring,
      show ∀ r : ℝ, r/2/2 = r/4 from fun _ => by ring] at e
  exact e

#print axioms XuGap.SeaEndpoint.abs_moment
#print axioms XuGap.SeaEndpoint.price_half

end XuGap.SeaEndpoint
