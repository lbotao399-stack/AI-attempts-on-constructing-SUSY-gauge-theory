import SelectedSector.BorelModes
import SelectedSector.CentralGap

/-! Spectral null sets on a central subspace can be tested exactly
on the jointly registered countable words of the selected sectors. -/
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

theorem Common.local_event (C : Common S F Λ) {A : Set Λ} (hA : MeasurableSet A)
    {E : Set FourMomentum} (hE : MeasurableSet E) (x : H) :
    (⟪C.p A x,S.read (spectralEvent E) x⟫_ℂ).re =
      ‖S.read (spectralEvent E) (C.p A x)‖^2 := by
  have he : C.p A (C.p A x) = C.p A x := by
    rw [←ContinuousLinearMap.mul_apply,C.P.meet _ _ hA hA,inter_self]
  have hc : C.p A (S.read (spectralEvent E) x) = S.read (spectralEvent E) (C.p A x) :=
    congrArg (fun B : H →L[ℂ] H => B x) (actualSectorsReadComm S (C.p A)
      (actualCommonGraph_U F C.total C.ground (actualCommonGraph_atomCovariant C.move)
        (C.p A) (C.P.graph A hA)) (spectralEvent_bounded hE)).eq
  rw [←event_square S hE,←hc,←ContinuousLinearMap.adjoint_inner_left (C.p A),
    C.P.adjoint A hA,he]

include h hs hΩ in
theorem Sample.event_read {A : Set Λ} (hA : MeasurableSet A)
    {E : Set FourMomentum} (hE : MeasurableSet E) (i : ℕ) :
    Integrable (fun l => ‖(T l).read (spectralEvent E) (value (G l) (C.r i))‖^2)
      (C.ν.restrict A) ∧
    (∫ l in A, ‖(T l).read (spectralEvent E) (value (G l) (C.r i))‖^2 ∂C.ν) =
      ‖S.read (spectralEvent E) (C.p A (value F (C.r i)))‖^2 := by
  have ht := h.spectral hs hΩ i A hA (Modes.event hE)
  have hr := integral_re ht.1
  have hre (z : ℂ) : RCLike.re z = z.re := rfl
  rw [ht.2,hre,C.local_event hA hE] at hr
  simpa only [hre,event_square _ hE] using And.intro ht.1.re hr

omit [CompleteSpace H] in
theorem event_null (S : JointSpectrum H) {E : Set FourMomentum} (hE : MeasurableSet E)
    (x : H) : S.μ x E = 0 ↔ S.read (spectralEvent E) x = 0 := by
  rw [S.event hE,ENNReal.ofReal_eq_zero]
  exact ⟨fun h => norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))),
    fun h => by simp [h]⟩

include h hs hΩ in
theorem Sample.event_null_iff {A : Set Λ} (hA : MeasurableSet A)
    {E : Set FourMomentum} (hE : MeasurableSet E) :
    (∀ x, S.μ (C.p A x) E = 0) ↔ ∀ᵐ l ∂C.ν.restrict A, ∀ x, (T l).μ x E = 0 := by
  have hw (i) : S.read (spectralEvent E) (C.p A (value F (C.r i))) = 0 ↔
      ∀ᵐ l ∂C.ν.restrict A, (T l).read (spectralEvent E) (value (G l) (C.r i)) = 0 := by
    obtain ⟨hi,he⟩ := h.event_read hs hΩ hA hE i
    rw [←norm_eq_zero,←sq_eq_zero_iff,←he]
    simpa only [Filter.EventuallyEq,Pi.zero_apply,sq_eq_zero_iff,norm_eq_zero] using
      integral_eq_zero_iff_of_nonneg (fun l => sq_nonneg _) hi
  simp_rw [event_null _ hE]
  constructor
  · intro hc
    filter_upwards [ae_restrict_of_ae (R.total_words h.word),
      ae_all_iff.2 (fun i => (hw i).mp (hc _))] with l hl hk
    have he : (T l).read (spectralEvent E) = 0 := dense_read hl hk
    intro x
    rw [he,ContinuousLinearMap.zero_apply]
  intro hc
  have he : S.read (spectralEvent E) * C.p A = 0 :=
    dense_read C.dense fun i => (hw i).mpr (hc.mono fun _ h₁ => h₁ _)
  intro x
  rw [←ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.zero_apply]

#print axioms XuGap.SelectedSector.Common.local_event
#print axioms XuGap.SelectedSector.Sample.event_read
#print axioms XuGap.SelectedSector.event_null
#print axioms XuGap.SelectedSector.Sample.event_null_iff
end XuGap.SelectedSector
