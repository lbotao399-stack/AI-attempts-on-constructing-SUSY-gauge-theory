import SelectedSector.PrimaryWard

/-! Complete the charge grading at the operator level before forming
the fields record. Neither thermal matrix elements of two charges
nor their parity on arbitrary smooth vectors are input data. -/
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

theorem Primary.odd (i : Fin 2) :
    R.G.Q i * R.grade.core = -(R.grade.core * R.G.Q i) ∧
    R.G.bar i * R.grade.core = -(R.grade.core * R.G.bar i) := by
  obtain ⟨r,hr⟩ := R.dense
  refine odd_dense (A:=Insert.act R.M) (p:=fun a => a.i.1)
    R.grade R.even r hr (R.G.adj i) (R.vacuum i).1
    (fun a => R.signed a.i.1 a.i.2 a.f) ?_
  rintro ⟨⟨p,w⟩,f,hf⟩
  change Signed R.grade.core (gradedDiff (R.G.Q i) (R.smear f p w) p) (!p)
  rw [R.q_action]
  exact R.signed _ _ _

theorem Primary.lower_odd (i : Fin 2) :
    (R.K.physicalLower S).Q i * R.grade.core = -(R.grade.core * (R.K.physicalLower S).Q i) ∧
    (R.K.physicalLower S).bar i * R.grade.core = -(R.grade.core * (R.K.physicalLower S).bar i) := by
  change originalLowerQ851 R.G i * R.grade.core = -(R.grade.core * originalLowerQ851 R.G i) ∧
    originalLowerBar851 R.G i * R.grade.core = -(R.grade.core * originalLowerBar851 R.G i)
  fin_cases i
  · exact ⟨(R.odd 1).2,(R.odd 1).1⟩
  · have hn (A : Module.End ℂ S.resolution.smooth) (ha : A * R.grade.core = -(R.grade.core * A)) :
        (-A) * R.grade.core = -(R.grade.core * (-A)) := by
      apply LinearMap.ext
      intro x
      have hh := DFunLike.congr_fun ha x
      simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg] at hh ⊢
      rw [hh]
    exact ⟨hn _ (R.odd 0).2,hn _ (R.odd 0).1⟩

#print axioms XuGap.SelectedSector.Primary.odd
#print axioms XuGap.SelectedSector.Primary.lower_odd
end XuGap.SelectedSector
