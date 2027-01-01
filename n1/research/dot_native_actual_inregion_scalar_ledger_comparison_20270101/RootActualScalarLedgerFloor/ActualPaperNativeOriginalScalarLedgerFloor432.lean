import ActualPaperNativeOriginalRelayPressure432

/-! Original actual adjacent balanced partitions propagate a fixed
reference compensated denominator floor along the literal scalar
ledger. The per-rung physical real pressure cost is explicit, and the
result does not impose another reference at the observing scale. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{M:ℕ→Side}
variable (Rseq:∀i,GramM (Scree.mid (M i) B))(Aseq:∀i,Loom (Scree.mid (M i) B))

def actualPaperNativeOriginalCompensatedPartition432(i:ℕ):ℂ:=
  partitionZ (actualPaperNativeOriginalScalarReset432 (Rseq i) (-(Rseq i).v)) P (Aseq i)

theorem actualPaperNativeOriginalCompensatedForward432(k:ℕ)
    (hbal:∀i<k,partitionZ (Rseq i) P (Aseq i)=partitionZ (Rseq (i+1)) P (Aseq (i+1))):
    actualPaperNativeOriginalCompensatedPartition432 (P:=P) Rseq Aseq k=
      Complex.exp ((Rseq 0).v-(Rseq k).v)*actualPaperNativeOriginalCompensatedPartition432 (P:=P) Rseq Aseq 0:=by
  have he:=actualPaperNativeOriginalResetChain432 (P:=P) Rseq Aseq (fun i=>-(Rseq i).v) k hbal
  unfold actualPaperNativeOriginalCompensatedPartition432
  rw [he,←mul_assoc,←Complex.exp_add]
  have hz:(Rseq 0).v-(Rseq k).v+ (-(Rseq 0).v- -(Rseq k).v)=0:=by ring
  rw [hz,Complex.exp_zero,one_mul]

theorem actualPaperNativeOriginalScalarLedgerRealBound432(k:ℕ)(cost:ℕ→ℝ)
    (hCost:∀i<k, |((Rseq (i+1)).v-(Rseq i).v).re|≤cost i):
    ((Rseq k).v-(Rseq 0).v).re≤∑i∈Finset.range k,cost i:=by
  have hs:∀t≤k,((Rseq t).v-(Rseq 0).v).re≤∑i∈Finset.range t,cost i:=by
    intro t
    induction t with
    | zero=>intro; simp
    | succ t ih=>
      intro ht
      have h1:=ih (Nat.le_of_succ_le ht)
      have h2:((Rseq (t+1)).v-(Rseq t).v).re≤cost t:=
        (le_abs_self _).trans (hCost t (Nat.lt_of_succ_le ht))
      rw [Finset.sum_range_succ]
      simp only [Complex.sub_re] at h1 h2 ⊢
      linarith
  exact hs k le_rfl

theorem actualPaperNativeOriginalCompensatedFloor432(k:ℕ)(cost:ℕ→ℝ)(d:ℝ)
    (hbal:∀i<k,partitionZ (Rseq i) P (Aseq i)=partitionZ (Rseq (i+1)) P (Aseq (i+1)))
    (hCost:∀i<k, |((Rseq (i+1)).v-(Rseq i).v).re|≤cost i)
    (hD:d≤‖actualPaperNativeOriginalCompensatedPartition432 (P:=P) Rseq Aseq 0‖)(hd:0≤d):
    d*Real.exp (-(∑i∈Finset.range k,cost i))≤
      ‖actualPaperNativeOriginalCompensatedPartition432 (P:=P) Rseq Aseq k‖:=by
  rw [actualPaperNativeOriginalCompensatedForward432 Rseq Aseq k hbal,norm_mul,Complex.norm_exp]
  have hb:=actualPaperNativeOriginalScalarLedgerRealBound432 Rseq k cost hCost
  have he:-(∑i∈Finset.range k,cost i)≤((Rseq 0).v-(Rseq k).v).re:=by
    simp only [Complex.sub_re] at hb ⊢
    linarith
  rw [mul_comm d]
  exact mul_le_mul (Real.exp_le_exp.mpr he) hD hd (Real.exp_nonneg _)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalCompensatedForward432
#print axioms Paper.actualPaperNativeOriginalScalarLedgerRealBound432
#print axioms Paper.actualPaperNativeOriginalCompensatedFloor432
