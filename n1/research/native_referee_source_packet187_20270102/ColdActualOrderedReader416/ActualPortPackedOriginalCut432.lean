import ActualPortOriginalAuxPhysicalBasisCore432
import ActualPortTargetHeatOrderedCut432
import ActualPortOriginalChargeIndependent432
import ActualPortOriginalPackedReference432
/-! Exact literal original Model → Single → physical target cut
and same unphased pair charge reindex. Original reference tickA
and physical lower complement are not independently selected. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}
local notation "V" => CSide m B
theorem actualPortPackedSingleCutMap432:
    ((Tset V)ᶜ.map (actualPortPhysicalSingleEquiv432 V).symm.toEmbedding)=actualPortTargetLowerCut432 V:=by
  ext i
  rcases i with ⟨x,b,a⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q,hq,h⟩
    have hq':q=actualPortPhysicalSingleEquiv432 V (x,b,a):=by
      exact ((actualPortPhysicalSingleEquiv432 V).symm_apply_eq).mp h
    subst q
    rw [Finset.mem_compl] at hq
    simp [Tset,upperP,plusHalf,actualPortPhysicalSingleEquiv432,actualPortMatterFieldEquiv432,
      actualPortTargetLowerCut432,actualPortTargetLowerCutCore432] at hq ⊢
    omega
  · intro h
    refine ⟨actualPortPhysicalSingleEquiv432 V (x,b,a),?_,(actualPortPhysicalSingleEquiv432 V).symm_apply_apply _⟩
    rw [Finset.mem_compl]
    simp [Tset,upperP,plusHalf,actualPortPhysicalSingleEquiv432,actualPortMatterFieldEquiv432,
      actualPortTargetLowerCut432,actualPortTargetLowerCutCore432] at h ⊢
    omega
theorem actualPortPackedOriginalUpper432:
    portW (helix V).symm (cutM (upperP V))=tickA V:=by
  ext i j
  by_cases h:i=j
  · subst j
    simp [portW,tickA,Tset,cutM]
  · simp [portW,tickA,Tset,cutM,h,(helix V).injective.ne h]
theorem actualPortPackedOriginalPair432(X:Sheen m B):
    portW (helix V).symm (Cfield (hook X∘node))=postC X:=rfl
theorem actualPortPackedSinglePair432(X:Sheen m B):
    portW (actualPortPhysicalSingleEquiv432 V).symm (postC X)=
      actualIndexReindex432 (actualPortMatterFieldEquiv432 V) (Cfield (hook X∘node)):=by
  ext i j
  rfl
theorem actualPortPackedSingleUpper432[LinearOrder (Tx V (Fin 3))]:
    portW (actualPortPhysicalSingleEquiv432 V).symm (tickA V)=
      @cutM (Tx V (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b) (actualPortTargetLowerCut432 V)ᶜ:=by
  ext i j
  have hm:(actualPortPhysicalSingleEquiv432 V i∈Tset V)↔i∈(actualPortTargetLowerCut432 V)ᶜ:=by
    have h:=congrArg (fun S:Finset (Tx V (Fin 3))=>i∈S) (actualPortPackedSingleCutMap432 (m:=m) (B:=B))
    simp at h
    simpa using not_congr h
  by_cases h:i=j
  · subst j
    simp only [portW,tickA,cutM,Matrix.submatrix_apply,Matrix.diagonal_apply,if_pos rfl,Equiv.symm_symm]
    have hmem:(helix V) (actualPortPhysicalSingleEquiv432 V i)∈upperP V↔i∈(actualPortTargetLowerCut432 V)ᶜ:=
      (by simp [Tset]: (helix V) (actualPortPhysicalSingleEquiv432 V i)∈upperP V↔actualPortPhysicalSingleEquiv432 V i∈Tset V).trans hm
    by_cases hb:i∈(actualPortTargetLowerCut432 V)ᶜ
    · simp only [if_true,if_pos hb,if_pos (hmem.mpr hb)]
    · simp only [if_true,if_neg hb,if_neg (fun h=>hb (hmem.mp h))]
  · simp [portW,tickA,cutM,h,(actualPortPhysicalSingleEquiv432 V).injective.ne h]
end
end Paper
#print axioms Paper.actualPortPackedSingleCutMap432
#print axioms Paper.actualPortPackedOriginalUpper432
#print axioms Paper.actualPortPackedOriginalPair432
#print axioms Paper.actualPortPackedSinglePair432
#print axioms Paper.actualPortPackedSingleUpper432
