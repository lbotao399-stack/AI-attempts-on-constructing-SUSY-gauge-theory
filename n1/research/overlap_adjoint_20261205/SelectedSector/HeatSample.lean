import SelectedSector.HeatRoster

/-! The common physical heat data and the two original compact Ward
identities suffice. Neither a current multiplet nor a stress test enters. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}

omit [Encodable I] [Encodable J] in
theorem Heat.state (D : Heat F L I J) :
    ∃ v : S.resolution.smooth, v ≠ 0 ∧ F.grade.core v = -v := by
  obtain ⟨i,f,v,hi,_,hv⟩ := D.bare.oddSmear
  exact actualOriginalOddState F hi f v hv

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

theorem Heat.sample (D : Heat F L I J) (C : Common S F Λ) (T : ActualOperators8Labels F) :
    ∃ X : ℕ → ActualGroundAtom F, ∃ R : Bundle D X C, Sample R.roster := by
  obtain ⟨i,f,_,_,hf,_⟩ := D.bare.oddSmear
  let Y := ℕ ⊕ (Σ n : ℕ, ℕ × ActualGridIndex n × ActualGridIndex n)
  let r : Y → List (ActualGroundAtom F) := fun y => match y with
    | .inl j => C.r j
    | .inr ⟨n,j,k,t⟩ => (C.r j).map fun a => a.shift (jointVector (difference n k t))
  obtain ⟨e,he⟩ := exists_surjective_nat Y
  obtain ⟨X,R,hR⟩ := D.register C T (r ∘ e) ⟨i,f,hf⟩
  have h (y : Y) : R.roster.contains (r y) := by
    obtain ⟨n,rfl⟩ := he y
    exact hR n
  exact ⟨X,R,fun j => h (.inl j),fun j n k t => h (.inr ⟨n,j,k,t⟩)⟩

#print axioms XuGap.SelectedSector.Heat.state
#print axioms XuGap.SelectedSector.Heat.sample
end XuGap.SelectedSector
