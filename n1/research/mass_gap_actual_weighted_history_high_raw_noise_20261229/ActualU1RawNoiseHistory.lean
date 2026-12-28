import XuGap.ActualD01HistoryWindow
import XuGap.ActualU1NormalizedBlockNoise
namespace XuGap.ActualU1RawNoiseHistory
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow ActualU1NormalizedBlockNoise
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω]
/-- Start from the actual canonical unweighted fine link law. -/
def fineHistory : HaarHistory r (Ω:=r.gaugeConfig) :=
  ⟨linkMeasure r.geometry.n,id,measurable_id,Measure.map_id⟩
/-- Actual raw conditional innovations of November §7.1 append to the same earlier record.
The original fine links are retained, rather than overwritten by the coarse update. -/
def appendRawNoise (h:HaarHistory r (Ω:=Ω)) (β κ:ℝ) (m:ℕ):
    HaarHistory r (Ω:=Ω×Config m) where
  law:=h.law.prod (rawNoiseProduct β κ m)
  links:=h.links∘Prod.fst
  measurable_links:=h.measurable_links.comp measurable_fst
  haar_marginal:=by
    rw [←Measure.map_map h.measurable_links measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul,h.haar_marginal]
/-- Actual coarse bonds depend on the earlier record through the predictor, while raw
innovations are integrated only once. This is not an independent coarse/fine draw. -/
def coarseRead {m:ℕ} (Q:Ω → Config m) (ω:Ω×Config m):Config m :=
  predictorUpdate (Q ω.1) ω.2
theorem coarse_read_measurable {m:ℕ} (Q:Ω → Config m) (hq:Measurable Q):
    Measurable (coarseRead Q) := by
  apply measurable_pi_iff.mpr
  intro b
  exact ((measurable_pi_apply b).comp measurable_snd).mul
    ((measurable_pi_apply b).comp (hq.comp measurable_fst))
omit [MeasurableSpace Ω] in
theorem conditional_coarse_read_exact {m:ℕ} (Q:Ω → Config m) (ω:Ω) (β κ:ℝ):
    Measure.map (fun Y=>coarseRead Q (ω,Y)) (rawNoiseProduct β κ m)=
      predictorProduct β κ (Q ω) :=
  predictor_product_exact β κ (Q ω)
#print axioms fineHistory
#print axioms appendRawNoise
#print axioms coarse_read_measurable
#print axioms conditional_coarse_read_exact
end
end XuGap.ActualU1RawNoiseHistory
