import SelectedSector.CentralGap

/-! Measurability of the actual spectral event comes from countably
many ordinary word readings, with no prior measurability of the gap
function. Passing to one threshold may discard arbitrarily small
positive probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}
variable {R : Roster C T G}

variable (h : Sample R) (hs : ∀ᵐ l ∂C.ν, Translates (T l) (G l))
    (hΩ : ∀ᵐ l ∂C.ν, (T l).cut 0 (G l).vacuum = (G l).vacuum)
    {d : ℝ}

include h hs hΩ in
theorem Sample.event (hd : 0 ≤ d) :
    NullMeasurableSet {l | (T l).HP d = 0} C.ν := by
  have hm (i : ℕ) : AEMeasurable (SelectedSector.weight C T G d i) C.ν := by
    simpa only [Measure.restrict_univ] using
      (h.weight hs hΩ hd univ MeasurableSet.univ i).1.aemeasurable
  have h₁ : NullMeasurableSet (⋂ i, {l | SelectedSector.weight C T G d i l = 0}) C.ν :=
    NullMeasurableSet.iInter fun i => by
      change NullMeasurableSet ((SelectedSector.weight C T G d i) ⁻¹' ({0} : Set ℝ)) C.ν
      exact (hm i).nullMeasurable (measurableSet_singleton (0:ℝ))
  apply h₁.congr
  filter_upwards [R.total_words h.word] with l hl
  apply propext
  change l ∈ (⋂ i, {l | SelectedSector.weight C T G d i l = 0}) ↔ (T l).HP d = 0
  rw [Set.mem_iInter]
  exact (band_test (T l) hd hl).symm

omit [∀ l, CompleteSpace (K l)] [MeasurableSpace Λ] in
theorem lower_event {l : Λ} {b : ℝ} (hb : b ≤ d) (hz : (T l).HP d = 0) :
    (T l).HP b = 0 := by
  have he := (T l).cut_HP b d
  rwa [min_eq_left hb,hz,mul_zero,eq_comm] at he

include h hs hΩ in
theorem Sample.large {M : Set Λ} (hM : MeasurableSet M) {q : ℝ} (hq : q < C.ν.real M)
    (ha : ∀ᵐ l ∂C.ν, l ∈ M → ∃ d : ℝ, 0 < d ∧ (T l).HP d = 0) :
    ∃ A ⊆ M, MeasurableSet A ∧ q < C.ν.real A ∧
      ∃ d : ℝ, 0 < d ∧ (∀ l ∈ A, (T l).HP d = 0) ∧ S.cut d * C.p A = S.cut 0 * C.p A := by
  letI := C.probability
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let E := fun n => M ∩ {l | (T l).HP (r n) = 0}
  have he (n) : NullMeasurableSet (E n) C.ν :=
    hM.nullMeasurableSet.inter (h.event hs hΩ (hr n).le)
  have ht : Monotone E := by
    intro i j hij l hl
    exact ⟨hl.1,lower_event (T:=T) (l:=l)
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) hl.2⟩
  have ha₀ : (⋃ n, E n) =ᵐ[C.ν] M := by
    filter_upwards [ha] with l hl
    apply propext
    change l ∈ (⋃ n, E n) ↔ l ∈ M
    rw [mem_iUnion]
    refine ⟨fun ⟨_,hn⟩ => hn.1,fun hm => ?_⟩
    obtain ⟨δ,hp,hz⟩ := hl hm
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hp)).exists
    exact ⟨n,hm,lower_event (T:=T) (l:=l) hn.le hz⟩
  have hv : Tendsto (fun n => C.ν.real (E n)) atTop (𝓝 (C.ν.real M)) := by
    rw [←measureReal_congr ha₀]
    exact (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
      (tendsto_measure_iUnion_atTop ht)
  obtain ⟨n,hn⟩ := (hv.eventually (lt_mem_nhds hq)).exists
  obtain ⟨A,hA,hm,heq⟩ := (he n).exists_measurable_subset_ae_eq
  have hz : ∀ l ∈ A, (T l).HP (r n) = 0 := fun _ hl => (hA hl).2
  exact ⟨A,fun _ hl => (hA hl).1,hm,(measureReal_congr heq).symm ▸ hn,r n,hr n,hz,
    (h.restricted hs hΩ (hr n).le A hm).mpr ((ae_restrict_iff' hm).mpr
      (Eventually.of_forall hz))⟩

#print axioms XuGap.SelectedSector.Sample.event
#print axioms XuGap.SelectedSector.lower_event
#print axioms XuGap.SelectedSector.Sample.large
end XuGap.SelectedSector
