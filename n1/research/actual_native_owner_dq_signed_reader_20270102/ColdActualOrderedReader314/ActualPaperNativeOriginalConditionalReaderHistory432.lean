import ActualPaperNativeOriginalConditionalReader432
/-! The original successive conditional whole reader, defined on
the same literal forest carrier history. One initial whole marked
reader is iterated; no independent read choice on each rung. Actual
map and evaluated-product integrability are explicit. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{M:ℕ→Side}
variable (R:∀i,GramM (Scree.mid (M i) B))(A:∀i,Loom (Scree.mid (M i) B))
variable (G:∀i,Ratio (Scree.mid (M i) B) (Scree.mid (M (i+1)) B))
variable (T:∀i,StepData (More (Scree.mid (M i) B)) (More (Scree.mid (M (i+1)) B)))
variable (q:ℕ→YM.Push.SectorMeasure.Chi)(d:ℕ→ℝ)(Q:ℕ→Op SU.Slot)

def actualPaperNativeOriginalConditionalReaderSeq432
    (f:Orbit (Scree.mid (M 0) B)→Phys (Scree.mid (M 0) B)→L[ℂ]ℂ):
    (i:ℕ)→Orbit (Scree.mid (M i) B)→Phys (Scree.mid (M i) B)→L[ℂ]ℂ
  | 0=>f
  | i+1=>actualPaperNativeOriginalConditionalReader432 (j:=j) (A i) (R (i+1)) (A (i+1))
      (G i) (T i) (q i) (d i) (Q i)
      (actualPaperNativeOriginalConditionalReaderSeq432 f i)

theorem actualPaperNativeOriginalConditionalReaderSeqNormalized432
    (k:ℕ)(f:Orbit (Scree.mid (M 0) B)→Phys (Scree.mid (M 0) B)→L[ℂ]ℂ)
    (E:∀i<k,RelayZ (R i) P (A i) (R (i+1)) (A (i+1)) (G i) (T i) (q i) (d i) (Q i))
    (hm:∀i<k,Integrable (fun X:Orbit (Scree.mid (M i) B)×Orbit (Scree.mid (M (i+1)) B)=>
      actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q f i X.1
        (integrated P (A i) (R (i+1)) (A (i+1)) (G i) (T i) (q i) (d i) (Q i) X.1 X.2))
      ((city (Scree.mid (M i) B)).prod (city (Scree.mid (M (i+1)) B))))
    (hI:∀i<k,∀ᵐW:Orbit (Scree.mid (M (i+1)) B)∂city (Scree.mid (M (i+1)) B),
      Integrable (fun V:Orbit (Scree.mid (M i) B)=>
        (actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q f i V).comp
          (actualPaperNativeOriginalIntegratedCLM432 (j:=j) (A i) (R (i+1)) (A (i+1))
            (G i) (T i) (q i) (d i) (Q i) V W)) (city (Scree.mid (M i) B))):
    actualPaperNativeOriginalLinearMarked432 (R 0) P (A 0) f/partitionZ (R 0) P (A 0)=
      actualPaperNativeOriginalLinearMarked432 (R k) P (A k)
        (actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q f k)/partitionZ (R k) P (A k):=by
  have hfin:∀i≤k,actualPaperNativeOriginalLinearMarked432 (R 0) P (A 0) f/partitionZ (R 0) P (A 0)=
    actualPaperNativeOriginalLinearMarked432 (R i) P (A i)
      (actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) R A G T q d Q f i)/partitionZ (R i) P (A i):=by
    intro i
    induction i with
    | zero=>intro; rfl
    | succ i ih=>
      intro hi
      have hlt:=Nat.lt_of_succ_le hi
      exact (ih (Nat.le_of_succ_le hi)).trans
        (actualPaperNativeOriginalConditionalReaderNormalized432 (E i hlt) _ (hm i hlt) (hI i hlt))
  exact hfin k le_rfl
end
end Paper
#print axioms Paper.actualPaperNativeOriginalConditionalReaderSeqNormalized432
