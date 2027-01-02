import SelectedSector.OddWord
import SelectedSector.LocalSpectrum

/-! The exact central support of nontrivial odd states can be
read on the original common space, before choosing any fiber. -/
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

include h in
theorem Sample.vanish (A : Set Λ) (hA : MeasurableSet A) (i : ℕ) :
    C.p A (value F (C.r i)) = 0 ↔
      ∀ᵐ l ∂C.ν.restrict A, value (U l).fields (C.r i) = 0 := by
  let x := value F (C.r i)
  have he := (h.word i).localized (h.word i) A hA
  have hx : ⟪C.p A x,x⟫_ℂ = ⟪C.p A x,C.p A x⟫_ℂ := by
    rw [←ContinuousLinearMap.adjoint_inner_left (C.p A),C.P.adjoint A hA,
      ←ContinuousLinearMap.mul_apply,C.P.meet _ _ hA hA,inter_self]
  have hr : Read (C.ν.restrict A) (C.p A x) (fun l => value (U l).fields (C.r i))
      (C.p A x) (fun l => value (U l).fields (C.r i)) := ⟨he.1,he.2.trans hx⟩
  obtain ⟨hi,hi'⟩ := hr.norm_sq
  change C.p A x = 0 ↔ _
  rw [←norm_eq_zero,←sq_eq_zero_iff,←hi',integral_eq_zero_iff_of_nonneg
    (fun _ => sq_nonneg _) hi]
  simp only [Filter.EventuallyEq,Pi.zero_apply,sq_eq_zero_iff,norm_eq_zero]

include h hp in
theorem Sample.odd_support (A : Set Λ) (hA : MeasurableSet A) :
    C.p A * F.grade.sign = C.p A ↔ ∀ᵐ l ∂C.ν.restrict A, ¬(U l).odd := by
  have he := ae_restrict_of_ae (s:=A) h.eligible
  constructor
  · intro g
    have hz (i : ℕ) : ∀ᵐ l ∂C.ν.restrict A, actualGroundWordParity (C.r i) = true →
        value (U l).fields (C.r i) = 0 := by
      by_cases hi : actualGroundWordParity (C.r i) = true
      · have hk := congrArg (fun B : H →L[ℂ] H => B (value F (C.r i))) g.symm
        simp only [ContinuousLinearMap.mul_apply,word_parity,if_pos hi,map_neg] at hk
        rw [eq_neg_iff_add_eq_zero,←two_smul ℂ,smul_eq_zero] at hk
        exact ((h.vanish A hA i).mp (hk.resolve_left two_ne_zero)).mono fun _ hl _ => hl
      · exact Eventually.of_forall fun _ hh => (hi hh).elim
    filter_upwards [he,ae_all_iff.mpr hz] with l hl ht
    intro ho
    obtain ⟨i,hi,hn⟩ := (Raw.odd_iff hl (hp l)).mp ho
    exact hn (ht i hi)
  intro hn
  apply C.on_words
  intro i
  rw [ContinuousLinearMap.mul_apply,word_parity]
  split
  · rename_i hi
    have hz : C.p A (value F (C.r i)) = 0 := by
      apply (h.vanish A hA i).mpr
      filter_upwards [he,hn] with l hl h0
      by_contra hne
      exact h0 ((Raw.odd_iff hl (hp l)).mpr ⟨i,hi,hne⟩)
    rw [map_neg,hz,neg_zero]
  · rfl

#print axioms XuGap.SelectedSector.Sample.vanish
#print axioms XuGap.SelectedSector.Sample.odd_support
end XuGap.SelectedSector
