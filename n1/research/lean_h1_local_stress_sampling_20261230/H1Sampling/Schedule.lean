import H1Sampling.Normalization
import Mathlib.Data.Finset.Preimage

/-! An explicit wall clearance and a finite batch at every integer.
Any injective numbering of the observations works. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

theorem coneSize_bound (x : Momentum) : coneSize x ≤ 2 * ‖x‖ := by
  have h : ‖x‖^2 = ‖timePart x‖^2 + ‖spatialPart x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  unfold coneSize
  nlinarith [norm_nonneg x, sq_nonneg (‖timePart x‖ - ‖spatialPart x‖)]

def clearance (z : Momentum) : ℝ := 2 * (‖z‖ + 1)

theorem sample_support (z : Momentum) (n : ℕ) :
    tsupport (localSample z n) ⊆ localCone (clearance z) := by
  apply closure_minimal _ (localCone_closed _)
  intro x hx
  have ha : x ∈ Function.support ((localBump z n).normed volume) :=
    fun e => hx (show ((localBump z n).normed volume x : ℂ) = 0 by rw [e,Complex.ofReal_zero])
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_eq_norm] at ha
  have hk : (localBump z n).rOut ≤ 1 :=
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change coneSize x ≤ 2 * (‖z‖ + 1)
  linarith [coneSize_bound x,norm_sub_norm_le x z]

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

abbrev ReadingIndex (K : TensorBasis V) :=
  Bool × K.L.indices × HookIdx × List (SampleLetter K) × List (SampleLetter K) × ℕ

theorem index_numbering (K : TensorBasis V) [Countable K.L.copy] :
    Nonempty (ReadingIndex K ↪ ℕ) := by
  letI : Countable (List (SampleLetter K)) := countable_words K
  haveI : Countable K.L.indices := by
    unfold SpinLayout.indices SpinLayout.places
    infer_instance
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (ReadingIndex K)
  exact ⟨⟨e,he⟩⟩

variable {K : TensorBasis V}

def readingBatch (e : ReadingIndex K ↪ ℕ) (z : ℕ → Momentum) (n : ℕ) :
    Finset (ReadingIndex K) :=
  ((Finset.range n).preimage e e.injective.injOn).filter fun i =>
    clearance (z i.2.2.2.2.2) < n

theorem readingBatch_mem (e : ReadingIndex K ↪ ℕ) (z : ℕ → Momentum)
    (i : ReadingIndex K) (n : ℕ) :
    i ∈ readingBatch e z n ↔ e i < n ∧ clearance (z i.2.2.2.2.2) < n := by
  simp only [readingBatch,Finset.mem_filter,Finset.mem_preimage,Finset.mem_range]

theorem readingBatch_eventual (e : ReadingIndex K ↪ ℕ) (z : ℕ → Momentum)
    (i : ReadingIndex K) : ∀ᶠ n in atTop, i ∈ readingBatch e z n := by
  filter_upwards [eventually_gt_atTop (e i),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z i.2.2.2.2.2)))]
      with n hn ht
  exact (readingBatch_mem e z i n).mpr ⟨hn,ht⟩

def oneReading (C : MultipletChart Z F) (U : SpinStress V) (z : ℕ → Momentum)
    (c : ℂ) (i : ReadingIndex K) (n : ℕ) : ℂ :=
  let u := orderedProbe c (sampleWord C K z i.2.2.2.1) (sampleWord C K z i.2.2.2.2.1)
  errorRead C U (C.label i.1 (K.basis i.2.1)) (localSample (z i.2.2.2.2.2) n) i.2.2.1 n u u

def batchCost (C : MultipletChart Z F) (U : SpinStress V) (z : ℕ → Momentum)
    (c : ℂ) (e : ReadingIndex K ↪ ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ readingBatch e z n, ‖oneReading C U z c i n‖

#print axioms XuGap.NativeSchwartz.coneSize_bound
#print axioms XuGap.NativeSchwartz.clearance
#print axioms XuGap.NativeSchwartz.sample_support
#print axioms XuGap.NativeSchwartz.ReadingIndex
#print axioms XuGap.NativeSchwartz.index_numbering
#print axioms XuGap.NativeSchwartz.readingBatch
#print axioms XuGap.NativeSchwartz.readingBatch_mem
#print axioms XuGap.NativeSchwartz.readingBatch_eventual
#print axioms XuGap.NativeSchwartz.oneReading
#print axioms XuGap.NativeSchwartz.batchCost

end XuGap.NativeSchwartz
