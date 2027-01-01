import ActualPaperNativeOriginalAEBalance432
import ActualPaperNativeOriginalGaugeMarkerChain432

/-! Bounded original scalar gauge marker along a literal finite original almost-everywhere fitted-stage chain. Uses exact original kernel, integrated carrier, AE stove and literal beam per rung; no all-orbit RelayZ or independent balance premise. -/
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

theorem actualPaperNativeOriginalAEGaugeMarkSeqMeasBound432
    (k:ℕ)
    (K:∀i<k,(Tseq i).IsKernel (Rseq (i+1)).beta group)
    (h:Orbit (Scree.mid (M 0) B)→ℂ)(C₀:ℝ)(hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    ∀i≤k,Measurable (actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h i) ∧
      ∀V,‖actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h i V‖≤C₀:=by
  intro i
  induction i with
  | zero=>intro; exact ⟨hMeas,hBound⟩
  | succ i ih=>
    intro hi
    obtain ⟨hm,hb⟩:=ih (Nat.le_of_succ_le hi)
    have ei:=K i (Nat.lt_of_succ_le hi)
    exact ⟨actualPaperNativeGaugeKernelPushMeas432 ei _ hm,
      actualPaperNativeGaugeKernelPushBound432 ei _ C₀ hb⟩

theorem actualPaperNativeOriginalAEGaugeMarkSeqNormalized432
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
    (h:Orbit (Scree.mid (M 0) B)→ℂ)(C₀:ℝ)(hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    actualPaperNativeOriginalLinearMarked432 (Rseq 0) P (Aseq 0)
      (actualPaperNativeOriginalGaugeMark432 _ h)/partitionZ (Rseq 0) P (Aseq 0)=
    actualPaperNativeOriginalLinearMarked432 (Rseq k) P (Aseq k)
      (actualPaperNativeOriginalGaugeMark432 _ (actualPaperNativeOriginalGaugeMarkSeq432 Rseq Tseq h k))/
      partitionZ (Rseq k) P (Aseq k):=by
  have hb:=actualPaperNativeOriginalAEGaugeMarkSeqMeasBound432 Rseq Tseq k K h C₀ hMeas hBound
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
      have hlt:=Nat.lt_of_succ_le hi
      exact (ih hle).trans (actualPaperNativeOriginalAEGaugeMarkRelayFromKernel432
        (K i hlt) (ht i hlt) (hOut i hlt) (hBeam i hlt) _ C₀ hmi hbi)
  exact hf k le_rfl

end
end Paper
#print axioms Paper.actualPaperNativeOriginalAEGaugeMarkSeqMeasBound432
#print axioms Paper.actualPaperNativeOriginalAEGaugeMarkSeqNormalized432
