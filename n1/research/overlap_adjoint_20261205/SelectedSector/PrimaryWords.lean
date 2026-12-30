import SelectedSector.PrimaryFields
import XuGap.ActualCommonRNGeneratedOddWitness
import XuGap.ActualPrimaryBareFiber

/-! The very same compact words supply cyclicity. A nonzero
empty-frame energy measurement on any one raw word suffices for
a nonvanishing odd compact smear. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)
variable [Countable J]

def Primary.mark (a : Insert (Bool × W)) : ActualGroundAtom R.fields := ⟨a.i,a.f,a.compact⟩

theorem Primary.word (l : List (Insert (Bool × W))) :
    R.fields.word (words R.fields (l.map R.mark)) = chain (Insert.act R.M) R.Ω l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.act R.M (R.fields.word (words R.fields (l.map R.mark))) =
      a.act R.M (chain (Insert.act R.M) R.Ω l)
    rw [ih]

def Primary.roster (n : ℕ) : List (ActualGroundAtom R.fields) :=
  (Classical.choose R.dense n).map R.mark

theorem Primary.roster_dense :
    Dense (↑(Submodule.span ℂ (range (fun i => value R.fields (R.roster i)))) : Set H) := by
  have he (i : ℕ) : value R.fields (R.roster i) =
      (chain (Insert.act R.M) R.Ω (Classical.choose R.dense i):H) :=
    congrArg Subtype.val (R.word _)
  simp_rw [he]
  exact Classical.choose_spec R.dense

theorem Primary.total : Dense (↑(R.fields.generated.map S.resolution.smooth.subtype) : Set H) :=
  actualOriginalWordCountable_dense R.fields (fun n => words R.fields (R.roster n)) R.roster_dense

theorem Primary.oddVector : ∃ v : H, v ≠ 0 ∧ R.grade.sign v = -v := by
  by_contra! hn
  have he (x : H) : R.grade.sign x = x := by
    by_contra hx
    exact hn (R.grade.sign x-x) (sub_ne_zero.mpr hx) (by
      rw [map_sub,R.grade.involution,neg_sub])
  have hg (u : S.resolution.smooth) : R.grade.core u = u := Subtype.ext (he u)
  have hz (x : S.resolution.smooth) (A : Module.End ℂ S.resolution.smooth)
      (ha : A * R.grade.core = -(R.grade.core * A)) : A x = 0 := by
    have h := DFunLike.congr_fun ha x
    simp only [Module.End.mul_apply,LinearMap.neg_apply,hg] at h
    rw [eq_neg_iff_add_eq_zero,←two_smul ℂ,smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  obtain ⟨w,hw⟩ := R.excitation
  have hq (i) := hz (D.read w) _ (R.odd i).1
  have hb (i) := hz (D.read w) _ (R.odd i).2
  have hp : R.G.P 0 (D.read w) = 0 := by
    have ht := DFunLike.congr_fun R.G.trace.symm (D.read w)
    simp only [Fin.sum_univ_two,LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,
      hq,hb,map_zero,zero_add,smul_eq_zero] at ht
    exact ht.resolve_left (by norm_num)
  exact hw (by rw [R.moment,hp,inner_zero_right])

#print axioms XuGap.SelectedSector.Primary.mark
#print axioms XuGap.SelectedSector.Primary.word
#print axioms XuGap.SelectedSector.Primary.roster
#print axioms XuGap.SelectedSector.Primary.roster_dense
#print axioms XuGap.SelectedSector.Primary.total
#print axioms XuGap.SelectedSector.Primary.oddVector
end XuGap.SelectedSector
