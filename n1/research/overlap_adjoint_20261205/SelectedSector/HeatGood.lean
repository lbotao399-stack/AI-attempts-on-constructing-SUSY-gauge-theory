import SelectedSector.HeatDraw

/-! The countable word, physical grade, full Gram, Lorentz and
spectral events intersect before choosing any representation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2900000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable (D : Heat F L I J) (A : ℕ → H →L[ℂ] H) (X : ℕ → ActualGroundAtom F)

variable (C : Common S F Λ)
local notation "V0" => D.vectors A X

def Heat.good (l : Λ) : Prop :=
  ∃ h : ActualRNGramGood C.p C.P V0 l,
    let G := fun i j => actualCommonCentralRNGram C.p C.P (V0 i) (V0 j) l
    letI := actualGramFiberNorm G h.1 h.2
    letI := actualGramFiberInner G h.1 h.2
    letI := actualGramFiber_complete G h.1 h.2
    Nonempty (Draw D A X (actualGramFiberBasis G h.1 h.2))

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

theorem Heat.good_ae (T : ActualOperators8Labels F) :
    ∃ A : ℕ → H →L[ℂ] H, ∀ᵐ l ∂C.ν, D.good A X C l := by
  obtain ⟨A,hA,hC,hB,hS,hK⟩ := D.unit C
  have hp := originalRNPhysicalBasisPoincareMetadataAE851 C.p C.P D.M D.b D.smear
    C.total C.ground C.move C.cyclic (wordBase X) D.charges (wordBase_zero X)
    (D.charges_comm C T) D.P D.g D.dense A hA (D.central C) hC D.position hB hS hK
  have hΓ := actualRNPhysicalGradeVacuum_ae D.positions C.p C.P D.M D.b C.total C.ground
    C.move (wordBase X) (D.seed A) (wordBase_zero X)
    (originalRNPhysicalAllOldIndex851 I 0) (D.grade A)
  have hw := acts_ae X D.positions C D.M D.b D.smear D.span (D.seed A) (D.comm A C T hA)
  refine ⟨A,?_⟩
  filter_upwards [hp,hΓ,hw,actualRNGramGood_ae C.p C.P (D.vectors A X) C.total C.ground C.move,
    actualCommonRNGram_vacuum_normalized C.p C.P C.total C.ground C.move] with l h₁ h₂ h₃ h h₀
  refine ⟨h,?_⟩
  let G := fun i j => actualCommonCentralRNGram C.p C.P (D.vectors A X i) (D.vectors A X j) l
  letI := actualGramFiberNorm G h.1 h.2
  letI := actualGramFiberInner G h.1 h.2
  letI := actualGramFiber_complete G h.1 h.2
  let v := actualGramFiberBasis G h.1 h.2
  obtain ⟨K,hr,hk,U,hu,hg,hm,hf⟩ := h₁ h
  have hv : ⟪v 0,v 0⟫_ℂ = 1 := by
    rw [show ⟪v 0,v 0⟫_ℂ = G 0 0 from actualGramFiberBasis_read G h.1 h.2 0 0]
    unfold G
    rw [D.vacuum]
    exact h₀
  exact D.draw (C:=C) A X v K hr hk U hu hg hm hf hv (h₂ h K) (h₃ h K hr)

#print axioms XuGap.SelectedSector.Heat.good
#print axioms XuGap.SelectedSector.Heat.good_ae
end XuGap.SelectedSector
