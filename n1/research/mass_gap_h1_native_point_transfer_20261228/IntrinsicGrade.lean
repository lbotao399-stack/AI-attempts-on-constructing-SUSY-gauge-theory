import D4Bridge.ChargeDensity

/-! A motion fixing the vacuum and mapping compact generators to fields of the same parity must commute with the physical grading. No lift of a central group element is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (F : ContinuumFields J.resolution ι)

theorem grade_at_letter (i : ι) (f : SpaceTest) (v : J.resolution.smooth) :
    F.grade.core ((F.smear i f).act v) =
      if F.parity i then -((F.smear i f).act (F.grade.core v)) else
        (F.smear i f).act (F.grade.core v) := by
  have h := F.odd_even i f v
  cases hp : F.parity i with
  | true =>
    simp only [Grading.output,hp,if_true,ContinuousLinearMap.neg_apply] at h
    simp only [if_true]
    apply Subtype.ext
    exact (neg_eq_iff_eq_neg.mp h.symm)
  | false =>
    simp only [Grading.output,hp,Bool.false_eq_true,if_false] at h
    simp only [Bool.false_eq_true,if_false]
    exact Subtype.ext h.symm

variable (T : Module.End ℂ J.resolution.smooth) (fix : T F.vacuum = F.vacuum)
    (atom : ∀ i (f : SpaceTest), HasCompactSupport ⇑f →
      ∃ j g, F.parity j = F.parity i ∧ ∀ x, T ((F.smear i f).act x) = (F.smear j g).act (T x))

include fix atom in
theorem grade_on_words (l : List (F.fields univ)) :
    F.grade.core (T (F.word l)) = T (F.grade.core (F.word l)) := by
  induction l with
  | nil =>
    have h : F.grade.core F.vacuum = F.vacuum := Subtype.ext F.evenVacuum
    rw [ContinuumFields.word,fix,h,fix]
  | cons a l ih =>
    obtain ⟨i,f,hf,_,he⟩ := a.property
    obtain ⟨j,g,hp,hm⟩ := atom i f hf
    rw [ContinuumFields.word,he,hm,grade_at_letter,grade_at_letter,hp,ih]
    split <;> simp only [map_neg,hm]

include fix atom in
theorem grade_on_space
    (dense : Dense (↑(F.generated.map J.resolution.smooth.subtype) : Set H))
    (U : H →L[ℂ] H) (lift : ∀ v, (T v : H) = U v) (x : H) :
    F.grade.sign (U x) = U (F.grade.sign x) := by
  have hgen : F.generated ≤ LinearMap.ker (F.grade.core * T - T * F.grade.core) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (grade_on_words F T fix atom l))
  have eq : (fun x => F.grade.sign (U x)) = fun x => U (F.grade.sign x) := by
    apply Continuous.ext_on dense (F.grade.sign.continuous.comp U.continuous)
      (U.continuous.comp F.grade.sign.continuous)
    rintro _ ⟨v,hv,rfl⟩
    have h : F.grade.core (T v) = T (F.grade.core v) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp (hgen hv))
    change F.grade.sign (U v) = U (F.grade.core v)
    rw [← lift,← lift]
    exact congrArg Subtype.val h
  exact congrFun eq x

#print axioms XuGap.NativeSchwartz.grade_at_letter
#print axioms XuGap.NativeSchwartz.grade_on_words
#print axioms XuGap.NativeSchwartz.grade_on_space
end XuGap.NativeSchwartz
