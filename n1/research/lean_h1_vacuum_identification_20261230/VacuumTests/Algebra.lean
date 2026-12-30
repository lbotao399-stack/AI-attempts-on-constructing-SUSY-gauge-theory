import XuGap.ParityMix
import XuGap.HookPhases
import XuGap.ColumnSupport
import XuGap.TwistedJacobi

/-! The polynomial constructors preserve compact localization, the common-domain adjoint and the declared fermion grade. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

variable {ι : Type} {F : ContinuumFields J.resolution ι}
    {O : Set Momentum} {p : Bool} {A : Module.End ℂ J.resolution.smooth}

theorem has_compact (ha : LocalPolynomial F O p A) :
    ∃ K, IsCompact K ∧ LocalPolynomial F K p A := by
  induction ha with
  | zero p => exact ⟨∅,isCompact_empty,.zero p⟩
  | unit => exact ⟨∅,isCompact_empty,.unit⟩
  | basic i f hf _ => exact ⟨_,hf,.basic i f hf Subset.rfl⟩
  | add _ _ a b =>
    obtain ⟨K,hk,ha⟩ := a
    obtain ⟨W,hw,hb⟩ := b
    exact ⟨K ∪ W,hk.union hw,.add (ha.enlarge subset_union_left) (hb.enlarge subset_union_right)⟩
  | scale z _ a =>
    obtain ⟨K,hk,h⟩ := a
    exact ⟨K,hk,.scale z h⟩
  | product _ _ a b =>
    obtain ⟨K,hk,ha⟩ := a
    obtain ⟨W,hw,hb⟩ := b
    exact ⟨K ∪ W,hk.union hw,.product (ha.enlarge subset_union_left) (hb.enlarge subset_union_right)⟩

theorem has_adjoint (ha : LocalPolynomial F O p A) :
    ∃ B, CoreAdjoint A B := by
  induction ha with
  | zero p => exact ⟨0,fun x y => by simp⟩
  | unit => exact ⟨1,fun x y => rfl⟩
  | basic i f _ _ => exact ⟨_,(F.smear i f).formal⟩
  | add _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,ha.add hb⟩
  | scale z _ a =>
    obtain ⟨_,h⟩ := a
    exact ⟨_,h.factor z⟩
  | product _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,ha.mul hb⟩

theorem grade (ha : LocalPolynomial F O p A) :
    F.grade.core * A * F.grade.core = if p then -A else A := by
  induction ha with
  | zero p => simp
  | unit => simpa using F.grade.involutive
  | basic i f _ _ => exact CoreField.grade_twice F.grade (F.odd_even i f)
  | @add p a b _ _ h k =>
    rw [mul_add,add_mul,h,k]
    cases p <;> simp [add_comm]
  | @scale p a z _ h =>
    rw [mul_smul_comm,smul_mul_assoc,h]
    cases p <;> simp
  | @product p q a b _ _ h k =>
    have ht : F.grade.core * (a*b) * F.grade.core =
        F.grade.core * a * F.grade.core * (F.grade.core * b * F.grade.core) := by
      simp only [mul_assoc,← mul_assoc F.grade.core F.grade.core,F.grade.involutive,one_mul]
    rw [ht,h,k]
    apply LinearMap.ext
    intro x
    cases p <;> cases q <;> simp [Module.End.mul_apply,LinearMap.neg_apply,map_neg]

#print axioms XuGap.VacuumTests.has_compact
#print axioms XuGap.VacuumTests.has_adjoint
#print axioms XuGap.VacuumTests.grade

end XuGap.VacuumTests
