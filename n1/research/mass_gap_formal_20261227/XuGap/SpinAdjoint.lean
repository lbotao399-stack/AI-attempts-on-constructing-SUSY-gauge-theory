import XuGap.BandTurn

/-!
# The conjugate polarization is forced by the supercharge adjoint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {u v : WeylPair} {g : L} {E j : ℝ} {e : GapScale} {D Y : ℝ → H →L[ℂ] H} {w : ℂ}

theorem ContinuumSector.spin_adjoint (X : ContinuumSector S L ι) (d : ℝ) (u : WeylPair) :
    ContinuousLinearMap.adjoint (X.spinBandQ d u) = X.spinBandBar d u := by
  have h (i : Fin 2) : ContinuousLinearMap.adjoint (X.fields.susy.bandQ X.energy i d) =
      X.fields.susy.bandBar X.energy i d := by
    by_cases hd : 0 ≤ d
    · simp only [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos hd,X.fields.susy.cut_adjoint]
    simp only [Superalgebra.bandQ,Superalgebra.bandBar,dif_neg hd,map_zero]
  rw [spinBandQ,spinBandBar,spinEval,spinEval,map_add,map_smulₛₗ,map_smulₛₗ,h,h]
  rfl

theorem ContinuumSector.bar_adjoint (X : ContinuumSector S L ι) (d : ℝ) (u : WeylPair) :
    ContinuousLinearMap.adjoint (X.spinBandBar d u) = X.spinBandQ d u := by
  rw [← X.spin_adjoint,ContinuousLinearMap.adjoint_adjoint]

def ContinuumSector.coreQ (X : ContinuumSector S L ι) (u : WeylPair) :=
  spinEval u X.fields.susy.Q

def ContinuumSector.coreBar (X : ContinuumSector S L ι) (u : WeylPair) :=
  spinEval (conj u) X.fields.susy.bar

theorem ContinuumSector.spin_on (X : ContinuumSector S L ι) (u : WeylPair)
    (he : 0 ≤ E) (v : H) :
    X.spinBandQ E u v = (X.coreQ u (X.energy.core he v) : H) ∧
    X.spinBandBar E u v = (X.coreBar u (X.energy.core he v) : H) := by
  simp only [spinBandQ,spinBandBar,Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he,
    spinEval,coreQ,coreBar]
  exact ⟨rfl,rfl⟩

#print axioms XuGap.ContinuumSector.spin_adjoint
#print axioms XuGap.ContinuumSector.bar_adjoint
#print axioms XuGap.ContinuumSector.spin_on

end XuGap
