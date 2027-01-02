import SelectedSector.PrimaryBare
import SelectedSector.Live
import XuGap.ActualCommonCenterPVMCombined

/-! The common probability is the spectral probability of the
actual full graph centre. No choice of a central PVM or assumed
multiplicity one is required. -/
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
section
variable [Countable J]

theorem Primary.common :
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      Nonempty (Common S R.fields Λ) := by
  letI := separable_bounded (letters R.M R.b) R.Ω (by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,alphabet_exact R.M R.Ω R.b
      (fun i => ⟨_,R.adjoint i⟩) R.basis R.ground]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp
      ((heatReach_iff R.M R.Ω (fun i => ⟨_,R.adjoint i⟩) R.ground).mp R.reach))
  obtain ⟨w,hw⟩ := TopologicalSpace.exists_dense_seq H
  let e : ℕ → H := fun n => Nat.casesOn n (R.Ω:H) w
  have he : DenseRange e := hw.mono (by
    rintro _ ⟨j,rfl⟩
    exact ⟨j+1,rfl⟩)
  obtain ⟨Λ,m,p,hp,hc⟩ := actualCommonCenterPVM_exists R.fields R.total R.ground R.translates e he rfl
  letI := m
  exact ⟨Λ,m,⟨⟨p,hp,hc,R.roster,R.roster_dense,R.ground,R.translates,R.generator 0⟩⟩⟩

end

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]
    {I : Type} [Encodable I] [Encodable J]

theorem Primary.live (T : Parameter R.P I) :
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, ∃ X : ℕ → ActualGroundAtom R.fields,
        ∃ B : Bundle (R.heat T) X C, Sample B.roster ∧ ∃ A, Live C B.raw A := by
  obtain ⟨Λ,m,⟨C⟩⟩ := R.common
  letI := m
  exact ⟨Λ,m,C,(R.heat T).live C R.tags.K⟩

#print axioms XuGap.SelectedSector.Primary.common
#print axioms XuGap.SelectedSector.Primary.live
end XuGap.SelectedSector
