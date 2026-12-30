import SelectedSector.HeatGood
import XuGap.ActualCommonRNTrueWordTotality

/-! Choice only fills a null complement and picks a realization inside
the proved event. All mixed readings are those of the prescribed RN
densities on the original probability space. -/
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

structure Bundle (D : Heat F L I J) (X : ℕ → ActualGroundAtom F) (C : Common S F Λ) where
  A : ℕ → H →L[ℂ] H
  idx : Λ → Λ
  same : idx =ᵐ[C.ν] id
  good : ∀ l, D.good A X C (idx l)

section
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]
theorem Heat.bundle (D : Heat F L I J) (X : ℕ → ActualGroundAtom F)
    (C : Common S F Λ) (T : ActualOperators8Labels F) : Nonempty (Bundle D X C) := by
  classical
  letI := C.probability
  obtain ⟨A,h⟩ := D.good_ae X C T
  obtain ⟨z,hz⟩ := h.exists
  refine ⟨⟨A,fun l => if D.good A X C l then l else z,?_,?_⟩⟩
  · filter_upwards [h] with l hl using if_pos hl
  · intro l
    dsimp only
    split
    · assumption
    · exact hz

end

variable (R : Bundle D X C)

def Bundle.gram (l : Λ) (i j : ℕ) :=
  actualCommonCentralRNGram C.p C.P (D.vectors R.A X i) (D.vectors R.A X j) (R.idx l)

def Bundle.fiber (l : Λ) :=
  actualGramFiber (R.gram l) (R.good l).choose.1 (R.good l).choose.2

instance Bundle.norm (l : Λ) : NormedAddCommGroup (R.fiber l) :=
  actualGramFiberNorm (R.gram l) (R.good l).choose.1 (R.good l).choose.2

instance Bundle.inner (l : Λ) : InnerProductSpace ℂ (R.fiber l) :=
  actualGramFiberInner (R.gram l) (R.good l).choose.1 (R.good l).choose.2

instance Bundle.complete (l : Λ) : CompleteSpace (R.fiber l) :=
  actualGramFiber_complete (R.gram l) (R.good l).choose.1 (R.good l).choose.2

def Bundle.basis (l : Λ) : ℕ → R.fiber l :=
  actualGramFiberBasis (R.gram l) (R.good l).choose.1 (R.good l).choose.2

def Bundle.draw (l : Λ) : Draw D R.A X (R.basis l) :=
  Classical.choice (R.good l).choose_spec

theorem Bundle.pair (l : Λ) (i j : ℕ) :
    ⟪R.basis l i,R.basis l j⟫_ℂ = R.gram l i j :=
  actualGramFiberBasis_read (R.gram l) (R.good l).choose.1 (R.good l).choose.2 i j

theorem Bundle.dense (l : Λ) :
    Dense (↑(Submodule.span ℂ (range (R.basis l))) : Set (R.fiber l)) := by
  letI := actualGramFiberNorm (R.gram l) (R.good l).choose.1 (R.good l).choose.2
  letI := actualGramFiberInner (R.gram l) (R.good l).choose.1 (R.good l).choose.2
  exact actualGramFiberTrueWords_dense (R.gram l) (R.good l).choose.1 (R.good l).choose.2
    id (fun _ i => i) (fun _ i => Submodule.subset_span (mem_range_self i)) (fun _ => tendsto_const_nhds)

#print axioms XuGap.SelectedSector.Bundle
#print axioms XuGap.SelectedSector.Heat.bundle
#print axioms XuGap.SelectedSector.Bundle.gram
#print axioms XuGap.SelectedSector.Bundle.fiber
#print axioms XuGap.SelectedSector.Bundle.norm
#print axioms XuGap.SelectedSector.Bundle.inner
#print axioms XuGap.SelectedSector.Bundle.complete
#print axioms XuGap.SelectedSector.Bundle.basis
#print axioms XuGap.SelectedSector.Bundle.draw
#print axioms XuGap.SelectedSector.Bundle.pair
#print axioms XuGap.SelectedSector.Bundle.dense
end XuGap.SelectedSector
