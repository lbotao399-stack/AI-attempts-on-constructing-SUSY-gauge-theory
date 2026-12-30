import TwistedVacuum.Schedule
import TwistedVacuum.Terminal

/-! Removing the auxiliary comparison in a fixed box. The two sectors use the same scalar. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily}

theorem transfer {A P U V w v : ℕ → ℝ}
    (h : ∀ᶠ N in atTop, |V N| ≤ U N)
    (ha : Tendsto (fun N => normalized w A N - normalized v U N) atTop (𝓝 0))
    (hp : Tendsto (fun N => normalized w P N - normalized v V N) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, |normalized w P N| ≤ normalized w A N + ε := by
  filter_upwards [h,Metric.tendsto_nhds.mp ha _ (half_pos he),
    Metric.tendsto_nhds.mp hp _ (half_pos he)] with N hN h₁ h₂
  have hw : |normalized v V N| ≤ normalized v U N := by
    rw [normalized,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
  rw [Real.dist_eq,sub_zero] at h₁ h₂
  have hb := abs_sub_abs_le_abs_sub (normalized w P N) (normalized v V N)
  linarith [neg_le_abs (normalized w A N - normalized v U N)]

structure Inputs {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
    (q : Scale) (S : Disk fam) (i : ℕ) (δ : ℝ) where
  originalA : Arrays X
  auxiliaryA : Arrays X
  originalP : Arrays X
  auxiliaryP : Arrays X
  extract : Extraction q X
  path : Schedule
  scalar : ℕ → ℝ
  comparison : Close originalA auxiliaryA
  seam : SeamBound q originalA originalP
  other_seam : SeamBound q auxiliaryA auxiliaryP
  same_step : CommonStep q originalP auxiliaryP
  terminalA : Stable originalA auxiliaryA (normalized (S.w δ i) (ZA fam δ i))
    (normalized scalar (path.A (fam.tr δ) i))
  terminalP : Stable originalP auxiliaryP
    (withShift (S.w δ i) (extract.sum originalA originalP) (ZP fam δ i))
    (withShift scalar (extract.sum auxiliaryA auxiliaryP) (path.P (fam.tr δ) i))
  sizeP : ∃ T, ∀ᶠ N in atTop,
    |withShift scalar (extract.sum auxiliaryA auxiliaryP) (path.P (fam.tr δ) i) N| ≤ T

variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale} {S : Disk fam} {δ : ℝ} {i : ℕ}

theorem Inputs.remove_P (d : Inputs (X := X) q S i δ) :
    Tendsto (fun N => Real.exp (-S.w δ i N) * ZP fam δ i N -
      Real.exp (-d.scalar N) * d.path.P (fam.tr δ) i N) atTop (𝓝 0) :=
  remove_shift d.extract d.comparison d.seam d.other_seam d.same_step d.terminalP d.sizeP

theorem Inputs.compare (d : Inputs (X := X) q S i δ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, |Real.exp (-S.w δ i N) * ZP fam δ i N| ≤
      Real.exp (-S.w δ i N) * ZA fam δ i N + ε :=
  transfer (scheduled_bound d.path (fam.tr δ) i) (d.terminalA.limit d.comparison)
    (remove_shift d.extract d.comparison d.seam d.other_seam d.same_step d.terminalP d.sizeP)
    ε he

#print axioms TwistedVacuum.transfer
#print axioms TwistedVacuum.Inputs
#print axioms TwistedVacuum.Inputs.remove_P
#print axioms TwistedVacuum.Inputs.compare

end TwistedVacuum
end
