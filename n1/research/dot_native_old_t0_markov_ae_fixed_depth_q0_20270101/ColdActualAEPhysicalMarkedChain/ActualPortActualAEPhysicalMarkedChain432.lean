import ActualPortActualAEPhysicalMarkedRelay432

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

theorem actualPortActualAEPhysicalMarkedChain432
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
    (f:∀i,Orbit (Scree.mid (M i) B)→Phys (Scree.mid (M i) B)→L[ℂ]ℂ)
    (hm:∀i<k,Integrable (fun X:Orbit (Scree.mid (M i) B)×Orbit (Scree.mid (M (i+1)) B)=>
      f i X.1 (integrated P (Aseq i) (Rseq (i+1)) (Aseq (i+1)) (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) X.1 X.2))
      ((city (Scree.mid (M i) B)).prod (city (Scree.mid (M (i+1)) B))))
    (hRead:∀i<k,∀ᵐ W:Orbit (Scree.mid (M (i+1)) B)∂city (Scree.mid (M (i+1)) B),
      (∫ V:Orbit (Scree.mid (M i) B),f i V
        (integrated P (Aseq i) (Rseq (i+1)) (Aseq (i+1)) (Gseq i) (Tseq i) (qseq i) (dseq i) (Qseq i) V W)
        ∂city (Scree.mid (M i) B))=f (i+1) W (denZ (Rseq (i+1)) P (Aseq (i+1)) W)):
    actualPaperNativeOriginalLinearMarked432 (Rseq 0) P (Aseq 0) (f 0)/partitionZ (Rseq 0) P (Aseq 0)=
      actualPaperNativeOriginalLinearMarked432 (Rseq k) P (Aseq k) (f k)/partitionZ (Rseq k) P (Aseq k):=by
  have hf:∀i≤k,actualPaperNativeOriginalLinearMarked432 (Rseq 0) P (Aseq 0) (f 0)/partitionZ (Rseq 0) P (Aseq 0)=
      actualPaperNativeOriginalLinearMarked432 (Rseq i) P (Aseq i) (f i)/partitionZ (Rseq i) P (Aseq i):=by
    intro i
    induction i with
    | zero=>intro; rfl
    | succ i ih=>
      intro hi
      have hle:=Nat.le_of_succ_le hi
      have hlt:=Nat.lt_of_succ_le hi
      exact (ih hle).trans (actualPortActualAEPhysicalMarkedRelay432
        (K i hlt) (ht i hlt) (hOut i hlt) (hBeam i hlt) (f i) (f (i+1)) (hm i hlt) (hRead i hlt))
  exact hf k le_rfl
end
end Paper
#print axioms Paper.actualPortActualAEPhysicalMarkedChain432
