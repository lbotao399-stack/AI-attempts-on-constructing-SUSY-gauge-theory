import CanonicalPairFrame
import PairedRawAlgebraBridge
import PairedReferencePhase
import ActualMarkedReceiver
set_option autoImplicit false
noncomputable section
namespace Paper.PairedReferenceFilled
open YM.CF YM.CF.Fock YM.CF.Fock.PairedPfPhase YM.CF.Fock.NativeReferenceBra
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Matrix Complex Finset
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable (N : ℕ+)
abbrev I (N : ℕ+) := PairSlot (pairCount N.val)

/-- The old chirality projector in the exact original paired basis;
only the actual native spin grading enters. -/
lemma plus_pair_projection : OldPairedPort.pairMatrixNative N (chirPlus N) =
    cutM (plusSet (nativePlus N.val)) := by
  ext i j
  unfold OldPairedPort.pairMatrixNative chirPlus cutM
  by_cases h : i=j
  · subst j
    rw [Matrix.reindex_apply]
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,smul_eq_mul,
      native_pair_chir_diagonal,Matrix.diagonal_apply_eq]
    cases hp : nativePlus N.val i.1 <;> norm_num [plusSet,chirSign,hp]
  · have hn := (pairToSlot N.val).injective.ne h
    simp [Matrix.reindex_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_ne hn,
      chir_offdiag _ _ hn,Matrix.diagonal_apply_ne _ h]

lemma paired_plus_pf : pf (PairedRawAlgebraBridge.donor N)
    (plusSet (nativePlus N.val))=1 := by
  let a := (Finset.univ.filter (fun i : Fin (pairCount N.val)=>nativePlus N.val i=true)).sort (·≤·)
  have ha : a.Pairwise (·<·) := Finset.sort_sorted_lt _
  have he : slots (CanonicalPairFrame.liftedPairs N a) = plusSet (nativePlus N.val) := by
    ext ⟨i,j⟩
    have hmem (l : List (Fin (pairCount N.val))) (p : I N) :
        p∈slots (CanonicalPairFrame.liftedPairs N l) ↔ p.1∈l := by
      induction l with
      | nil=>simp [CanonicalPairFrame.liftedPairs,slots]
      | cons x l ih=>
        rcases p with ⟨b,d⟩;fin_cases d <;> simp [CanonicalPairFrame.liftedPairs,slots,ih]
    rw [hmem]
    simp [a,plusSet]
  rw [←he]
  apply pf_ordered_pairs _ (PairedRawAlgebraBridge.donor_skew N)
  rw [PairedRawAlgebraBridge.donor_formula]
  exact CanonicalPairFrame.ordered_lifted N a ha

/-- Exact old paired native reference, not chosen up to norm. -/
lemma paired_ref_eq : filled (OldPairedPort.pairMatrixNative N (chirPlus N))
      (PairedRawAlgebraBridge.donor N) = basisKet (plusSet (nativePlus N.val)) := by
  rw [plus_pair_projection]
  let V : UNI (I N) := 1
  have htw : twist V (cutM (plusSet (nativePlus N.val))) = cutM (plusSet (nativePlus N.val)) := by
    simp [V,twist_formula]
  rw [←htw,placed,stratum_pf]
  have hC : congrC (star V) (PairedRawAlgebraBridge.donor N) = PairedRawAlgebraBridge.donor N := by
    simp [V,congrC]
  rw [hC,paired_plus_pf,one_smul]
  rw [←quant_column]
  change acts (quant (1 : Op (I N))) _ = _
  rw [quant_one,act_one]

/-- The exact same chirality projection transports to the literal
physical opposite-cut coordinate system. -/
lemma literal_ref_port : portW (OldPairedPort.pairToTrue N)
      (OldPairedPort.pairMatrixNative N (chirPlus N)) =
    PhysicalPort.targetPort (ActualMarkedReceiver.literalPlus N) := by
  rw [OldPairedPort.port_reindex,plus_reindex]
  rfl

end Paper.PairedReferenceFilled
