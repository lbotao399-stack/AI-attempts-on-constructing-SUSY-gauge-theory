import XuGap.ScaledPolar
import XuGap.PolarVariation

/-!
# The charge variation of a translated compressed word
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable (X : ContinuumSector S L ι) (e : GapScale)
    (u : WeylPair) {E : ℝ} (he : 0 < E) (hu : spinRay u 0 = 1)

include he in
theorem ContinuumSector.polar_cut :
    Commute (S.cut E) (X.rayQ u E) ∧ Commute (S.cut E) (X.rayBar u E) := by
  have h (i : Fin 2) :
      Commute (S.cut E) (X.fields.susy.bandQ X.energy i E) ∧
      Commute (S.cut E) (X.fields.susy.bandBar X.energy i E) := by
    rw [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he.le,dif_pos he.le]
    have k (x : H) : X.energy.core he.le (S.cut E x) = X.energy.core he.le x :=
      Subtype.ext (X.energy.idem E he.le x)
    constructor
    · apply ContinuousLinearMap.ext
      intro x
      change S.cut E (X.fields.susy.Q i (X.energy.core he.le x)) =
        (X.fields.susy.Q i (X.energy.core he.le (S.cut E x)) : H)
      rw [k]
      exact (X.fields.susy.preserve X.energy he.le (X.energy.core_fixed he.le x) i).1
    apply ContinuousLinearMap.ext
    intro x
    change S.cut E (X.fields.susy.bar i (X.energy.core he.le x)) =
      (X.fields.susy.bar i (X.energy.core he.le (S.cut E x)) : H)
    rw [k]
    exact (X.fields.susy.preserve X.energy he.le (X.energy.core_fixed he.le x) i).2
  exact ⟨spinEval_commute u (fun i => (h i).1),spinEval_commute (conj u) (fun i => (h i).2)⟩

include he in
theorem ContinuumSector.scaled_cut :
    Commute ((S.rescale e).cut E) (X.scaledQ e u E) ∧
    Commute ((S.rescale e).cut E) (X.scaledBar e u E) := by
  have h := X.polar_cut u (mul_pos e.property.1 he)
  simp only [S.rescale_cut,Commute,SemiconjBy,ContinuumSector.scaledQ,ContinuumSector.scaledBar,
    mul_smul_comm,smul_mul_assoc,h.1.eq,h.2.eq,and_self]

include he in
theorem ContinuumSector.scaled_move (x : Momentum) :
    Commute ((S.rescale e).move x) (X.scaledQ e u E) ∧
    Commute ((S.rescale e).move x) (X.scaledBar e u E) := by
  have h := X.polar_move u (mul_pos e.property.1 he) ((e:ℝ)⁻¹ • x)
  simp only [S.rescale_move,Commute,SemiconjBy,ContinuumSector.scaledQ,ContinuumSector.scaledBar,
    mul_smul_comm,smul_mul_assoc,h.1.eq,h.2.eq,and_self]

omit [CompleteSpace H] in
include he in
theorem JointSpectrum.full_even (S : JointSpectrum H) {Q : H →L[ℂ] H}
    (hc : Commute (S.cut E) Q) (hm : ∀ x, Commute (S.move x) Q)
    (D : H →L[ℂ] H) (x : Momentum) :
    bandAct Q false (S.fullShift E x D) = S.fullShift E x (bandAct Q false D) := by
  rw [S.fullShift_apply he.le,S.fullShift_apply he.le,← S.transport_even hm]
  apply congrArg (S.transport x)
  change rotatedAction Q false (compressed (S.cut E) D) =
    compressed (S.cut E) (rotatedAction Q false D)
  simp only [compressed,rotatedAction,LinearMap.smul_apply,gradedAction_even,
    mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  simp only [mul_assoc,hc.eq]
  rw [← mul_assoc Q (S.cut E),← hc.eq, mul_assoc]

#print axioms XuGap.ContinuumSector.polar_cut
#print axioms XuGap.ContinuumSector.scaled_cut
#print axioms XuGap.ContinuumSector.scaled_move
#print axioms XuGap.JointSpectrum.full_even

end XuGap
