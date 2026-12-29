import SeaStage

/-! Arbitrary joint sharp errors on the original positive history.
The public bound counts the actual pairings, not the ambient matrix size. -/

noncomputable section
open MeasureTheory Finset Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1400000

variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]

theorem plan_count (d : ℕ) :
    (plans d).card = ∏ i ∈ range d, (2*i+1) := by
  induction d with
  | zero => simp [plans]
  | succ d ih =>
    rw [plans,card_product,card_univ,Fintype.card_option,Fintype.card_fin,ih,
      prod_range_succ,mul_comm]

section Bins
variable (d : ℕ) (H : Ω → Finset ℝ)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ)
  (w : Plan d → Ω → (Fin d → ℝ) → ℂ)
  (x y : Plan d → Ω → Fin d → ℝ → ℂ)

def binDelta (p : Plan d) (ω : Ω) (b : τ) : ℂ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin d => H ω) with cell p ω f = b,
    w p ω f * ((∏ i, x p ω i (f i)) - ∏ i, y p ω i (f i))

def variation (t : Ω → Finset τ) (ω : Ω) : ℝ :=
  ∑ b ∈ t ω, ‖∑ p ∈ plans d, binDelta d H cell w x y p ω b‖

theorem total_variation (μ : Measure Ω) (t : Ω → Finset τ)
    {W B E : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hc : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => H ω),
      cell p ω f ∈ t ω)
    (hw : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => H ω),
      ‖w p ω f‖ ≤ W)
    (hb : ∀ p ∈ plans d, ∀ᵐ ω ∂μ, ∀ i, ∑ c ∈ H ω, (‖x p ω i c‖ + ‖y p ω i c‖) ≤ B)
    (hp : ∀ p ∈ plans d, ∀ i, Integrable (fun ω => price (H ω) (x p ω) (y p ω) i) μ)
    (he : ∀ p ∈ plans d, ∀ i, (∫ ω, price (H ω) (x p ω) (y p ω) i ∂μ) ≤ E)
    (hm : ∀ p ∈ plans d, AEStronglyMeasurable
      (fun ω => resolved (H ω) (t ω) (cell p ω) (w p ω) (x p ω) (y p ω)) μ)
    (ht : AEStronglyMeasurable (variation d H cell w x y t) μ) :
    Integrable (variation d H cell w x y t) μ ∧
    (∫ ω, variation d H cell w x y t ω ∂μ) ≤
      (plans d).card * (W * ((d:ℝ) * E * B^(d-1))) := by
  have h (p) (h : p ∈ plans d) :=
    history_variation μ H t (cell p) (w p) (x p) (y p) hW hB
      (hc p h) (hw p h) (hb p h) (hp p h) (he p h) (hm p h)
  have a := pattern_integral μ (plans d) t (binDelta d H cell w x y)
    (fun _ => W * ((Fintype.card (Fin d) : ℝ) * E * B ^ (Fintype.card (Fin d) - 1)))
    (fun p h' => (h p h').1) (fun p h' => (h p h').2) ht
  simpa only [sum_const,nsmul_eq_mul,Fintype.card_fin] using a

end Bins

section Actual

variable (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ)
  (w : Plan d → Ω → (Fin d → ℝ) → ℂ)
  (y : Plan d → Ω → Fin d → ℝ → ℂ) (t : Ω → Finset τ)

def stageError :=
  variation d (heights ∘ links) cell w (signedBin s links d z) y t

/-- One common measure and one actual ordered coefficient, against an
arbitrary comparison array. The deterministic budget is needed only on
admitted links. Prices are integrated on the actual positive measure. -/
theorem sharp_stage (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho)
    {W B E : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hc : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hw : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W)
    (hb : ∀ p ∈ plans d, ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → ∀ i,
      ∑ c ∈ heights (links ω), (‖signedBin s links d z p ω i c‖ + ‖y p ω i c‖) ≤ B)
    (hi : ∀ p ∈ plans d, ∀ i, Integrable
      (fun ω => price (heights (links ω)) (signedBin s links d z p ω) (y p ω) i)
        (sea s.reference μ links s.mass))
    (he : ∀ p ∈ plans d, ∀ i,
      (∫ ω, price (heights (links ω)) (signedBin s links d z p ω) (y p ω) i
        ∂sea s.reference μ links s.mass) ≤ E)
    (hm : ∀ p ∈ plans d, AEStronglyMeasurable
      (fun ω => resolved (heights (links ω)) (t ω) (cell p ω) (w p ω)
        (signedBin s links d z p ω) (y p ω)) (sea s.reference μ links s.mass))
    (ht : AEStronglyMeasurable (stageError s links d z cell w y t)
      (sea s.reference μ links s.mass)) :
    IsProbabilityMeasure (sea s.reference μ links s.mass) ∧
    Integrable (stageError s links d z cell w y t) (sea s.reference μ links s.mass) ∧
    (∫ ω, stageError s links d z cell w y t ω ∂sea s.reference μ links s.mass) ≤
      (plans d).card * (W * ((d:ℝ) * E * B^(d-1))) := by
  refine ⟨stage_probability s μ links hl hp hr,
    total_variation d (heights ∘ links) cell w (signedBin s links d z) y _
      t hW hB hc hw ?_ hi he hm ht⟩
  intro p h
  filter_upwards [stage_admitted s μ links hl] with ω ha
  exact hb p h ω ha

omit [MeasurableSpace Ω] in
/-- No masks and one common bin recover the uncut difference on each
draw, before taking its norm. -/
theorem uncut_delta (z' : Ω → Fin (2*d) → s.reference.slots → ℂ) (ω : Ω) :
    (∑ p ∈ plans d, binDelta d (heights ∘ links) (fun _ _ _ => ())
      (fun _ _ _ => 1) (signedBin s links d z) (signedBin s links d z') p ω ()) =
    spectralWord s links d z ω - spectralWord s links d z' ω := by
  simp [binDelta,spectralWord,Finset.sum_sub_distrib]

end Actual

#print axioms XuGap.PositiveHistory.plan_count
#print axioms XuGap.PositiveHistory.total_variation
#print axioms XuGap.PositiveHistory.sharp_stage
#print axioms XuGap.PositiveHistory.uncut_delta

end XuGap.PositiveHistory
