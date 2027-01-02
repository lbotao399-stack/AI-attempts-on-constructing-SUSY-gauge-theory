import Su2Block.Push

/-! Multiplication by bounded Borel link spectators and restriction to a measurable fine event before transport. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (D : Density n)

def weight {f : Config n → ℂ} (h : Bounded n f) : Density n where
  read U := f U • D.read U
  bounded p := h.mul (D.bounded p)

theorem indicator_bound {S : Set (Config n)} (hs : MeasurableSet S) :
    Bounded n (S.indicator (fun _ => 1)) := by
  refine ⟨measurable_const.indicator hs,1,zero_le_one,fun U => ?_⟩
  by_cases hu : U ∈ S <;> simp [hu]

def restrict {S : Set (Config n)} (hs : MeasurableSet S) : Density n :=
  weight D (indicator_bound hs)

theorem restrict_read {S : Set (Config n)} (hs : MeasurableSet S) (U : Config n)
    (p : Bra (Slot n)) :
    (restrict D hs).read U p = S.indicator (fun X => D.read X p) U := by
  change S.indicator (fun _ => (1:ℂ)) U * D.read U p = _
  by_cases hu : U ∈ S <;> simp [hu]

theorem restrict_total {S : Set (Config n)} (hs : MeasurableSet S) :
    total (restrict D hs) = ∫ U in S, D.read U 1 ∂linkMeasure n := by
  simp only [total,restrict_read,integral_indicator hs]

theorem block_event (A : Density (n*3)) {S : Set (Config (n*3))} (hs : MeasurableSet S)
    {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    (∫ V, (block (restrict A hs)).read V (P V) ∂linkMeasure n) =
      ∫ U in S, A.read U (pull (mean U) (1/3) (P (path U))) ∂linkMeasure (n*3) := by
  rw [retained _ h,← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun U => by
    by_cases hu : U ∈ S <;> simp [restrict_read,hu])

theorem event_source (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial r)
    {μ : ℝ} (h : finiteTest r μ P) {S : Set r.gaugeConfig} (hs : MeasurableSet S) :
    total (restrict (microscopic r m P h) hs) / denominator (n:=r.geometry.n) r.beta m =
      testIntegral r m P S := by
  rw [restrict_total,testIntegral,integral_div]
  simp only [microscopic_empty]

end XuGap.Su2Construction.Block
end
