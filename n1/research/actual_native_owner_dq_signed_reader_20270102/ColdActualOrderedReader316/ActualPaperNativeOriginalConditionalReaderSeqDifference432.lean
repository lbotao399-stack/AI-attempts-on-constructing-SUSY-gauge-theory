import ActualPaperNativeOriginalConditionalReaderDifference432
import ActualPaperNativeOriginalConditionalReaderHistory432
/-! Exact linear difference of two actual marked conditional histories
using the same original R/A/G/T and common forest carrier; no separate
choice of renormalization or fitted error estimate. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {B:Side}{j:ℕ}{M:ℕ→Side}
variable (R:∀i,GramM (Scree.mid (M i) B))(A:∀i,Loom (Scree.mid (M i) B))
variable (G:∀i,Ratio (Scree.mid (M i) B) (Scree.mid (M (i+1)) B))
variable (T:∀i,StepData (More (Scree.mid (M i) B)) (More (Scree.mid (M (i+1)) B)))
variable (q:ℕ→YM.Push.SectorMeasure.Chi)(d:ℕ→ℝ)(Q:ℕ→Op SU.Slot)

theorem actualPaperNativeOriginalConditionalReaderSeqSub432
    (f g:Orbit (Scree.mid (M 0) B)→Phys (Scree.mid (M 0) B)→L[ℂ]ℂ)(k:ℕ)
    (hI:∀i<k,∀W:Orbit (Scree.mid (M (i+1)) B),∀h:Orbit (Scree.mid (M 0) B)→Phys (Scree.mid (M 0) B)→L[ℂ]ℂ,h=f∨h=g→
      Integrable (fun V:Orbit (Scree.mid (M i) B)=>
        (actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q h i V).comp
          (actualPaperNativeOriginalIntegratedCLM432 (j:=j) (A i) (R (i+1)) (A (i+1)) (G i) (T i) (q i) (d i) (Q i) V W))
        (city (Scree.mid (M i) B))):
    ∀i≤k,actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q (f-g) i=
      actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q f i-
      actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q g i:=by
  intro i
  induction i with
  | zero=>intro; rfl
  | succ i ih=>
    intro hi
    have hlt:=Nat.lt_of_succ_le hi
    simp only [actualPaperNativeOriginalConditionalReaderSeq432,ih (Nat.le_of_succ_le hi)]
    funext W
    exact actualPaperNativeOriginalConditionalReaderSub432 _ _ W
      (hI i hlt W f (Or.inl rfl)) (hI i hlt W g (Or.inr rfl))
end
end Paper
#print axioms Paper.actualPaperNativeOriginalConditionalReaderSeqSub432
