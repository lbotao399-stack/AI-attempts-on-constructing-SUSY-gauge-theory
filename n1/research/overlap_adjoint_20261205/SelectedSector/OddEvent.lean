import SelectedSector.OddSupport

/-! Full-measure oddness is equivalent to the absence of a
positive central summand with trivial grading. A single common odd
state already forces a positive-measure family of pure odd sectors. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H W L Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)]
    [∀ l, InnerProductSpace ℂ (K l)] [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)} {U : ∀ l, Raw (T l) W L}
    {R : Roster C T (fun l => (U l).fields)}
variable (h : Sample R) (hp : ∀ l, (U l).fields.parity = F.parity)

include h hp in
theorem Sample.odd_event : NullMeasurableSet {l | (U l).odd} C.ν := by
  have hm (i : ℕ) : NullMeasurableSet
      {l | actualGroundWordParity (C.r i) = true ∧ value (U l).fields (C.r i) ≠ 0} C.ν := by
    by_cases hi : actualGroundWordParity (C.r i) = true
    · have hx := ((h.word i).read (h.word i)).norm_sq.1.aemeasurable.nullMeasurable
        (measurableSet_singleton (0:ℝ))
      simp only [hi,true_and]
      simpa only [Set.preimage,Set.mem_singleton_iff,sq_eq_zero_iff,norm_eq_zero,
        Set.compl_setOf] using hx.compl
    · simp [hi]
  apply (NullMeasurableSet.iUnion hm).congr
  filter_upwards [h.eligible] with l hl
  apply propext
  change l ∈ (⋃ i, {l | actualGroundWordParity (C.r i) = true ∧
    value (U l).fields (C.r i) ≠ 0}) ↔ (U l).odd
  rw [mem_iUnion]
  exact (Raw.odd_iff hl (hp l)).symm

include h hp in
theorem Sample.odd_ae_iff :
    (∀ᵐ l ∂C.ν, (U l).odd) ↔
    ∀ A, MeasurableSet A → C.p A * F.grade.sign = C.p A → C.ν A = 0 := by
  constructor
  · intro ha A hA he
    have hx := (ae_restrict_iff' hA).mp ((h.odd_support hp A hA).mp he)
    apply measure_mono_null _ (ae_iff.mp (ha.and hx))
    intro l hl hg
    exact hg.2 hl hg.1
  intro hb
  obtain ⟨A,hA,hm,he⟩ := (h.odd_event hp).compl.exists_measurable_subset_ae_eq
  rw [ae_iff]
  change C.ν {l | (U l).odd}ᶜ = 0
  rw [←measure_congr he]
  exact hb A hm ((h.odd_support hp A hm).mpr ((ae_restrict_iff' hm).mpr
    (Eventually.of_forall fun _ hl => hA hl)))

include h hp in
theorem Sample.odd_positive (ho : ∃ v : S.resolution.smooth, v ≠ 0 ∧ F.grade.core v = -v) :
    0 < C.ν {l | (U l).odd} := by
  obtain ⟨i,hi,hn⟩ := odd_index C (G:=F) rfl C.dense ho
  apply pos_iff_ne_zero.mpr
  intro hz
  have h0 : ∀ᵐ l ∂C.ν.restrict univ, ¬(U l).odd := by
    rw [Measure.restrict_univ,ae_iff]
    simpa only [not_not] using hz
  have he := (h.odd_support hp univ MeasurableSet.univ).mpr h0
  rw [C.P.one,one_mul] at he
  have hx := word_parity (C.r i)
  rw [he,ContinuousLinearMap.one_apply,if_pos hi,eq_neg_iff_add_eq_zero,←two_smul ℂ,
    smul_eq_zero] at hx
  exact hn (hx.resolve_left two_ne_zero)

#print axioms XuGap.SelectedSector.Sample.odd_event
#print axioms XuGap.SelectedSector.Sample.odd_ae_iff
#print axioms XuGap.SelectedSector.Sample.odd_positive
end XuGap.SelectedSector
