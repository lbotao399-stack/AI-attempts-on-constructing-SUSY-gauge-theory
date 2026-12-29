import SeaTickets

/-! Combining the actual measure, source incidence, inverse-row estimate
and pre-averaging sharp norm. Only row data remain to be estimated. -/

noncomputable section
open MeasureTheory Finset Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1800000

variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ)
  (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)

/-- Sharp comparison for simultaneous substitutions of any rows of the
actual ordered raw word. There is no hypothesis on any product moment. -/
theorem from_rows (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho)
    {W R M : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (hM : 0 < M)
    (hz : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → ∀ j,
      rowSize (z ω j) ≤ R ∧ rowSize (z' ω j) ≤ R)
    (hi : ∀ j, Integrable (fun ω => rowDifference s links d z z' j ω ^ 2)
      (sea s.reference μ links s.mass))
    (he : ∀ j, (∫ ω, rowDifference s links d z z' j ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ M^2)
    (hc : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hw : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W)
    (hm : ∀ p ∈ plans d, ∀ i, AEStronglyMeasurable (fun ω => price (heights (links ω))
      (signedBin s links d z p ω) (signedBin s links d z' p ω) i)
      (sea s.reference μ links s.mass))
    (hd : ∀ p ∈ plans d, AEStronglyMeasurable
      (fun ω => resolved (heights (links ω)) (t ω) (cell p ω) (w p ω)
        (signedBin s links d z p ω) (signedBin s links d z' p ω)) (sea s.reference μ links s.mass))
    (ht : AEStronglyMeasurable (stageError s links d z cell w (signedBin s links d z') t)
      (sea s.reference μ links s.mass)) :
    IsProbabilityMeasure (sea s.reference μ links s.mass) ∧
    Integrable (stageError s links d z cell w (signedBin s links d z') t)
      (sea s.reference μ links s.mass) ∧
    (∫ ω, stageError s links d z cell w (signedBin s links d z') t ω
      ∂sea s.reference μ links s.mass) ≤
      (plans d).card * (W * ((d:ℝ) * (2*R*M) * (2*(R^2/s.mass))^(d-1))) := by
  have h (p) (h : p ∈ plans d) (i : Fin d) :=
    signed_change s μ links d z z' hl hp hr hR hM hz hi he p i (hm p h i)
  have h0 := residual_mass_pos s hr
  refine sharp_stage s μ links d z cell w (signedBin s links d z') t hl hp hr hW
    (by positivity : 0 ≤ 2*(R^2/s.mass)) hc hw ?_
    (fun p h' i => (h p h' i).1) (fun p h' i => (h p h' i).2) hd ht
  intro p _ ω ha i
  rw [sum_add_distrib,two_mul]
  exact add_le_add
    (signed_cap s links d z hr p ω ha (fun j => (hz ω ha j).1) i)
    (signed_cap s links d z' hr p ω ha (fun j => (hz ω ha j).2) i)

#print axioms XuGap.PositiveHistory.from_rows

end XuGap.PositiveHistory
