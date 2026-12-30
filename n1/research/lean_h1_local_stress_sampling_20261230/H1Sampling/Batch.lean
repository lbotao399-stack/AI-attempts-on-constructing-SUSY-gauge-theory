import H1Sampling.Schedule

/-! Failure can be witnessed by one fixed ordered reading, with the
same positive discrepancy at all sufficiently late stages as a lower
bound. Success forces every cleared finite sum to vanish identically. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {U : SpinStress V}
    (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)
variable {K : TensorBasis V} {z : ℕ → Momentum} {c : ℂ}
    (cover : pointLabels C) (hz : DenseRange z) (hc : c^2 ≠ (conj c)^2)

omit [MeasurableSpace Λ] in
theorem component_le {e : ReadingIndex K ↪ ℕ} {i : ReadingIndex K} {n : ℕ}
    (h : i ∈ readingBatch e z n) :
    ‖oneReading C U z c i n‖ ≤ batchCost C U z c e n :=
  Finset.single_le_sum (f := fun k => ‖oneReading C U z c k n‖)
    (fun _ _ => norm_nonneg _) h

include P he hd in
theorem cleared_read_zero (h : C.translationLimit U) {i : ReadingIndex K} {n : ℕ}
    (ht : clearance (z i.2.2.2.2.2) < n) : oneReading C U z c i n = 0 := by
  let w : StressNormalization C U := ⟨he,hd,h⟩
  have h1 : 1 ≤ (n:ℝ) := by
    unfold clearance at ht
    linarith [norm_nonneg (z i.2.2.2.2.2)]
  unfold oneReading
  dsimp only
  rw [errorRead_eq,w.exact_charge P (localSample_compact _ _) (sample_support _ _) ht h1,sub_self]

include P he hd in
theorem batch_zero (h : C.translationLimit U) (z : ℕ → Momentum) (c : ℂ)
    (e : ReadingIndex K ↪ ℕ) (n : ℕ) : batchCost C U z c e n = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [cleared_read_zero P he hd h ((readingBatch_mem _ _ _ _).mp hi).2,norm_zero]

include P he hd cover hz hc in
theorem fixed_failure (K : TensorBasis V) (h : ¬C.translationLimit U) :
    ∃ i : ReadingIndex K, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in atTop, ε ≤ ‖oneReading C U z c i n‖ := by
  have hf : ¬sampledNormalization C U K z c :=
    mt (sampled_iff P he hd cover hz hc).mp h
  unfold sampledNormalization readsAt smallCofinal at hf
  dsimp only at hf
  push_neg at hf
  obtain ⟨p,k,j,l,r,m,ε,hε,N,hN⟩ := hf
  exact ⟨(p,k,j,l,r,m),ε,hε,eventually_atTop.mpr ⟨N,hN⟩⟩

include P he hd cover hz hc in
theorem batch_failure (e : ReadingIndex K ↪ ℕ) (h : ¬C.translationLimit U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ batchCost C U z c e n := by
  obtain ⟨i,ε,hε,hf⟩ := fixed_failure P he hd cover hz hc K h
  refine ⟨ε,hε,?_⟩
  filter_upwards [hf,readingBatch_eventual e z i] with n hn hmem
  exact hn.trans (component_le hmem)

def batchTest (C : MultipletChart Z F) (U : SpinStress V) (z : ℕ → Momentum)
    (c : ℂ) (e : ReadingIndex K ↪ ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, batchCost C U z c e n < ε

include P he hd cover hz hc in
theorem batch_iff (e : ReadingIndex K ↪ ℕ) : batchTest C U z c e ↔ C.translationLimit U := by
  constructor
  · intro data
    by_contra h
    obtain ⟨ε,hε,hf⟩ := batch_failure P he hd cover hz hc e h
    obtain ⟨N,hN⟩ := eventually_atTop.mp hf
    obtain ⟨n,hn,hlt⟩ := data ε hε N
    exact (not_lt.mpr (hN n hn)) hlt
  · intro h ε hε N
    exact ⟨N,le_rfl,(batch_zero P he hd h z c e N).trans_lt hε⟩

#print axioms XuGap.NativeSchwartz.component_le
#print axioms XuGap.NativeSchwartz.cleared_read_zero
#print axioms XuGap.NativeSchwartz.batch_zero
#print axioms XuGap.NativeSchwartz.fixed_failure
#print axioms XuGap.NativeSchwartz.batch_failure
#print axioms XuGap.NativeSchwartz.batchTest
#print axioms XuGap.NativeSchwartz.batch_iff

end XuGap.NativeSchwartz
