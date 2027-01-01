import ActualPaperNativeOriginalGaugePushMeas432

/-! The bounded original scalar gauge marker is transported through a literal finite chain of original RelayZ instances, with one normalization per stage. -/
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

def actualPaperNativeOriginalGaugeMarkSeq432
    (h:Orbit (Scree.mid (M 0) B)→ℂ): (i:ℕ)→Orbit (Scree.mid (M i) B)→ℂ
  | 0=>h
  | i+1=>actualPaperNativeOriginalGaugePush432 (R':=Rseq (i+1)) (T:=Tseq i)
      (actualPaperNativeOriginalGaugeMarkSeq432 h i)

theorem actualPaperNativeOriginalGaugeMarkSeqMeasBound432
    (k:ℕ)
    (E:∀i<k,RelayZ (Rseq i) P (Aseq i) (Rseq (i+1)) (Aseq (i+1))
      (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i))
    (h:Orbit (Scree.mid (M 0) B)→ℂ)(C₀:ℝ)(hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    ∀i≤k,Measurable (actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h i) ∧
      ∀V,‖actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h i V‖≤C₀:=by
  intro i
  induction i with
  | zero=>intro; exact ⟨hMeas,hBound⟩
  | succ i ih=>
    intro hi
    obtain ⟨hm,hb⟩:=ih (Nat.le_of_succ_le hi)
    have ei:=E i (Nat.lt_of_succ_le hi)
    exact ⟨actualPaperNativeOriginalGaugePushMeas432 ei _ hm,
      actualPaperNativeOriginalGaugePushBound432 ei _ C₀ hb⟩

theorem actualPaperNativeOriginalGaugeMarkSeqNormalized432
    (k:ℕ)
    (E:∀i<k,RelayZ (Rseq i) P (Aseq i) (Rseq (i+1)) (Aseq (i+1))
      (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i))
    (h:Orbit (Scree.mid (M 0) B)→ℂ)(C₀:ℝ)(hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    actualPaperNativeOriginalLinearMarked432 (Rseq 0) P (Aseq 0)
      (actualPaperNativeOriginalGaugeMark432 _ h)/partitionZ (Rseq 0) P (Aseq 0)=
    actualPaperNativeOriginalLinearMarked432 (Rseq k) P (Aseq k)
      (actualPaperNativeOriginalGaugeMark432 _ (actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h k))/
      partitionZ (Rseq k) P (Aseq k):=by
  have hb:=actualPaperNativeOriginalGaugeMarkSeqMeasBound432 Rseq Aseq Gseq Tseq qseq dseq Qseq k E h C₀ hMeas hBound
  have hf:∀i≤k,actualPaperNativeOriginalLinearMarked432 (Rseq 0) P (Aseq 0)
      (actualPaperNativeOriginalGaugeMark432 _ h)/partitionZ (Rseq 0) P (Aseq 0)=
    actualPaperNativeOriginalLinearMarked432 (Rseq i) P (Aseq i)
      (actualPaperNativeOriginalGaugeMark432 _ (actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h i))/
      partitionZ (Rseq i) P (Aseq i):=by
    intro i
    induction i with
    | zero=>intro; rfl
    | succ i ih=>
      intro hi
      have hle:=Nat.le_of_succ_le hi
      obtain ⟨hmi,hbi⟩:=hb i hle
      exact (ih hle).trans (actualPaperNativeOriginalBoundedGaugeMarkRelay432
        (E i (Nat.lt_of_succ_le hi)) _ C₀ hmi hbi)
  exact hf k le_rfl

end
end Paper
#print axioms Paper.actualPaperNativeOriginalGaugeMarkSeqMeasBound432
#print axioms Paper.actualPaperNativeOriginalGaugeMarkSeqNormalized432
