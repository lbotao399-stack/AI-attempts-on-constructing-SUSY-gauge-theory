import ActualPortFixedOriginalLinearMarked432
import ActualPaperNativeOriginalAEConditionalReaderHistory432
import ActualPaperNativeOriginalConditionalReaderHistory432

/-! Exact physical marked chain on the same original carrier as the scalar AE chain. Each physical reader and its marked read and integrability are explicit; no scalar Markov contraction is attributed to fermion insertions. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{M:ℕ→Side}
variable (Rseq:∀i,GramM (Scree.mid (M i) B))(Aseq:∀i,Loom (Scree.mid (M i) B))
variable (Gseq:∀i,Ratio (Scree.mid (M i) B) (Scree.mid (M (i+1)) B))
variable (Tseq:∀i,StepData (More (Scree.mid (M i) B)) (More (Scree.mid (M (i+1)) B)))
variable (qseq:ℕ→YM.Push.SectorMeasure.Chi)(dseq:ℕ→ℝ)(Qseq:ℕ→Op SU.Slot)

theorem actualPaperNativeOriginalFixedConditionalReaderSeq432
    (k:ℕ)
    (K:∀i<k,(Tseq i).IsKernel (Rseq (i+1)).beta group)
    (ht:∀i<k,Integrable (fun X:Orbit (Scree.mid (M i) B)×Orbit (Scree.mid (M (i+1)) B)=>
      integrated P (Aseq i) (Rseq (i+1)) (Aseq (i+1)) (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) X.1 X.2)
      ((Scree.city (Scree.mid (M i) B)).prod (Scree.city (Scree.mid (M (i+1)) B))))
    (hOut:∀i<k,∀ᵐV:Orbit (Scree.mid (M i) B)∂Scree.city (Scree.mid (M i) B),
      Scree.stove P (Aseq i) (Rseq (i+1)) (Aseq (i+1)) (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) V=denZ (Rseq i) P (Aseq i) V)
    (hBeam:∀i<k,∀V:Orbit (Scree.mid (M i) B),∀W:Orbit (Scree.mid (M (i+1)) B),
      inner ℂ (mateK (Scree.mid (M i) B))
        (integrated P (Aseq i) (Rseq (i+1)) (Aseq (i+1)) (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) V W)=
      (Tseq i).density (Rseq (i+1)).beta W.1 V.1 • inner ℂ (mateK (Scree.mid (M (i+1)) B))
        (denZ (Rseq (i+1)) P (Aseq (i+1)) W))
    (F:YM.CF.Fixed.Test (Scree.mid (M 0) B))
    (hm:∀i<k,Integrable (fun X:Orbit (Scree.mid (M i) B)×Orbit (Scree.mid (M (i+1)) B)=>
      actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) Rseq Aseq Gseq Tseq qseq dseq Qseq (actualPortFixedOriginalLinearReader432 _ F) i X.1
        (integrated P (Aseq i) (Rseq (i+1)) (Aseq (i+1)) (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) X.1 X.2))
      ((city (Scree.mid (M i) B)).prod (city (Scree.mid (M (i+1)) B))))
    (hI:∀i<k,∀ᵐW:Orbit (Scree.mid (M (i+1)) B)∂city (Scree.mid (M (i+1)) B),
      Integrable (fun V:Orbit (Scree.mid (M i) B)=>
        (actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) Rseq Aseq Gseq Tseq qseq dseq Qseq (actualPortFixedOriginalLinearReader432 _ F) i V).comp
          (actualPaperNativeOriginalIntegratedCLM432 (j:=j) (Aseq i) (Rseq (i+1)) (Aseq (i+1))
            (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) V W)) (city (Scree.mid (M i) B))):
    YM.CF.Fixed.evalNormalized P (Rseq 0) (Aseq 0) F=
      actualPaperNativeOriginalLinearMarked432 (Rseq k) P (Aseq k)
        (actualPaperNativeOriginalConditionalReaderSeq432 (j:=j) Rseq Aseq Gseq Tseq qseq dseq Qseq (actualPortFixedOriginalLinearReader432 _ F) k)/partitionZ (Rseq k) P (Aseq k):=by
  rw [actualPortFixedOriginalNormalizedLinear432]
  exact actualPaperNativeOriginalAEConditionalReaderSeqNormalized432 (P:=P)
    Rseq Aseq Gseq Tseq qseq dseq Qseq k K ht hOut hBeam
    (actualPortFixedOriginalLinearReader432 _ F) hm hI
end
end Paper
#print axioms Paper.actualPaperNativeOriginalFixedConditionalReaderSeq432
