import D4Bridge.JointEstimate
import D4Bridge.RefinedGap

/-! For each input band one eventually obtains the same leading constant, uniformly in the crop centres and spatial test. The threshold may still depend on the band and the actual approximating fields. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

def inputCost (X : ContinuumSector S Λ ι) (m : ℕ) (C : ℝ) (b : ContDiffBump (0:ℝ)) : ℝ :=
  4*((2*tableCost 2 m C (timeBump b) 1) * ‖(X.fields.vacuum : H)‖ + ‖(X.fields.vacuum:H)‖)^2+6

theorem inputCost_nonneg (X : ContinuumSector S Λ ι) (m : ℕ) (C : ℝ)
    (b : ContDiffBump (0:ℝ)) : 0 ≤ inputCost X m C b := by
  unfold inputCost
  positivity

theorem slice_refined (w : WardLocality X.fields)
    {D : ℝ → H →L[ℂ] H} {m : ℕ} {C : ℝ} (h : SliceGrowth D m C)
    (a : SliceApprox X e r true D) (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j k l, j-i ≤ δ → l-k ≤ δ →
      ∀ (g : Spatial → ℂ), Continuous g → Integrable g → Integrable (fun x => ‖g x‖^2) →
      ∀ v : H, ‖∫ y, g y • S.transport (spaceVector y)
        (tableRight S e h (timeBump b) (n+1))
        (S.read (actualTransverseCropSymbol ((1+(n:ℝ))*e)
          (mul_nonneg (by positivity) e.property.1.le) i j k l) v)‖^2 ≤
        inputCost X m C b * ‖v‖^2 *
        (volume.real (closedBall (0:Spatial) (6*((e:ℝ)⁻¹*(r+b.rOut)))) * ∫ x, ‖g x‖^2) := by
  have hs := slice_joint h a b n
  simp only [columnBall,map_zero,smul_zero] at hs
  exact joint_refined w hs (mul_pos (by positivity) e.property.1)
    (add_le_add (table_vacuum S X.ground e h (timeBump b) n) le_rfl)
    (add_le_add (table_vacuum S X.ground e h.star (timeBump b) n) le_rfl)

#print axioms XuGap.NativeSchwartz.inputCost
#print axioms XuGap.NativeSchwartz.inputCost_nonneg
#print axioms XuGap.NativeSchwartz.slice_refined
end XuGap.NativeSchwartz
