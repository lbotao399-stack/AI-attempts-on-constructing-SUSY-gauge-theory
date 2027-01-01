import ActualPaperNativeOriginalScalarReset432

/-! Original literal RelayZ balance and scalar reset pressure. Each
relay uses its own true native fields and original density; only the
independent complex scalar v is shifted after a valid relay. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {m C B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {R:GramM (Scree.mid m B)}{P:Grasp Y B e}{A:Loom (Scree.mid m B)}
variable {R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}

/-- Exact original one-step pressure factor for distinct scalar
choices. Requires the actual original RelayZ, not a new transition
law; no invariance of masked scalar perturbations is inferred. -/
theorem actualPaperNativeOriginalResetRelay432
    (E:RelayZ R P A R' A' G T q d Q)(z w:ℂ):
    partitionZ (actualPaperNativeOriginalScalarReset432 R z) P A=
      Complex.exp (z-w)*partitionZ (actualPaperNativeOriginalScalarReset432 R' w) P A':=by
  rw [actualPaperNativeOriginalResetPartition432,actualPaperNativeOriginalResetPartition432,
    Scree.balanceX E,←mul_assoc,←Complex.exp_add]
  rw [sub_add_cancel]

/-- Removing only the constant original v at each valid rung isolates
the exact exp(R'.v−R.v) pressure factor. No positivity or log branch. -/
theorem actualPaperNativeOriginalZeroVRelay432
    (E:RelayZ R P A R' A' G T q d Q):
    partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A=
      Complex.exp (R'.v-R.v)*partitionZ (actualPaperNativeOriginalScalarReset432 R' (-R'.v)) P A':=by
  have h:=actualPaperNativeOriginalResetRelay432 E (-R.v) (-R'.v)
  have he:(-R.v)-(-R'.v)=R'.v-R.v:=by ring
  rw [he] at h
  exact h

/-- The exact scalar reset factors telescope along a finite family of
original balanced partitions. The hypothesis is the actual native
partition equality supplied by the original RelayZ.balanceX at each
rung; this theorem does not construct those relays. -/
theorem actualPaperNativeOriginalResetChain432
    {M:ℕ→Side}(Rseq:∀i,GramM (Scree.mid (M i) B))
    (Aseq:∀i,Loom (Scree.mid (M i) B))(z:ℕ→ℂ)
    (k:ℕ)(hbal:∀i<k,partitionZ (Rseq i) P (Aseq i)=partitionZ (Rseq (i+1)) P (Aseq (i+1))):
      partitionZ (actualPaperNativeOriginalScalarReset432 (Rseq 0) (z 0)) P (Aseq 0)=
        Complex.exp (z 0-z k)*partitionZ (actualPaperNativeOriginalScalarReset432 (Rseq k) (z k)) P (Aseq k):=by
  have hstep:∀ t≤k,partitionZ (Rseq 0) P (Aseq 0)=partitionZ (Rseq t) P (Aseq t):=by
    intro t; induction t with
    | zero=>intro; rfl
    | succ t ih=>intro ht; exact (ih (Nat.le_of_succ_le ht)).trans (hbal t (Nat.lt_of_succ_le ht))
  have h0:=hstep k le_rfl
  rw [actualPaperNativeOriginalResetPartition432,actualPaperNativeOriginalResetPartition432,
    h0,←mul_assoc,←Complex.exp_add,sub_add_cancel]

end
end Paper
#print axioms Paper.actualPaperNativeOriginalResetRelay432
#print axioms Paper.actualPaperNativeOriginalZeroVRelay432
#print axioms Paper.actualPaperNativeOriginalResetChain432
