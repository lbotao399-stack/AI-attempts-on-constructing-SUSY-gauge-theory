import SelectedSector.BandRead

/-! Equality of the two actual projections on a central subspace
is equivalent to a common threshold almost everywhere on that set.
No assumption that the projection at zero is rank one on the mixture. -/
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
theorem Sample.zero_weight (hd : 0 ≤ d) (A : Set Λ) (hA : MeasurableSet A) (i : ℕ) :
    S.cut d (C.p A (value F (C.r i))) = S.cut 0 (C.p A (value F (C.r i))) ↔
      ∀ᵐ l ∂C.ν.restrict A, SelectedSector.weight C T G d i l = 0 := by
  obtain ⟨hi,he⟩ := h.weight hs hΩ hd A hA i
  rw [←sub_eq_zero,←norm_eq_zero,←sq_eq_zero_iff,←he]
  exact integral_eq_zero_iff_of_nonneg (fun l => sq_nonneg _) hi

include h hs hΩ in
theorem Sample.restricted (hd : 0 ≤ d) (A : Set Λ) (hA : MeasurableSet A) :
    S.cut d * C.p A = S.cut 0 * C.p A ↔ ∀ᵐ l ∂C.ν.restrict A, (T l).HP d = 0 := by
  have ht : ∀ᵐ l ∂C.ν.restrict A,
      (T l).HP d = 0 ↔ ∀ i, SelectedSector.weight C T G d i l = 0 := by
    filter_upwards [ae_restrict_of_ae (R.total_words h.word)] with l hl
    exact band_test (T l) hd hl
  constructor
  · intro he
    have ha (i) := (h.zero_weight hs hΩ hd A hA i).mp
      (congrArg (fun B : H →L[ℂ] H => B (value F (C.r i))) he)
    filter_upwards [ht,ae_all_iff.2 ha] with l hl he' using hl.mpr he'
  intro he
  have ha : ∀ᵐ l ∂C.ν.restrict A, ∀ i, SelectedSector.weight C T G d i l = 0 :=
    (ht.and he).mono fun _ hh => hh.1.mp hh.2
  exact dense_read C.dense fun i =>
    (h.zero_weight hs hΩ hd A hA i).mpr (ae_all_iff.mp ha i)

include h hs hΩ in
theorem Sample.entire (hd : 0 ≤ d) :
    S.HP d = 0 ↔ ∀ᵐ l ∂C.ν, (T l).HP d = 0 := by
  rw [no_energy S hd]
  simpa only [C.P.one,mul_one,Measure.restrict_univ] using
    h.restricted hs hΩ hd univ MeasurableSet.univ

#print axioms XuGap.SelectedSector.Sample.zero_weight
#print axioms XuGap.SelectedSector.Sample.restricted
#print axioms XuGap.SelectedSector.Sample.entire
end XuGap.SelectedSector
