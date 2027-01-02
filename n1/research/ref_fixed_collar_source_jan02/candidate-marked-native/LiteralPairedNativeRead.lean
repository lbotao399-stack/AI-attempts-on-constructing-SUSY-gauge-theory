import ActualFilledKet
import PairedReferenceFilled
import PairedRawAlgebraBridge
import LiteralWordOldFock
import LiteralSlotSubstitution
set_option autoImplicit false
noncomputable section
namespace Paper.LiteralPairedNativeRead
open YM.CF YM.CF.Fock YM.CF.Fock.NativeExteriorBridge YM.CF.Fock.NativeReferenceBra
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open Step17Source.Occupied.Reindex Step17Source.Occupied.Orientation
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2PairParticleHole
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2ActualParticleHoleWick XuGap.ActualU2TopReferenceVacuum
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable (N : ℕ+)

/-- Exact row relation through the old shift and paired coordinate
permutation, evaluated on the resulting physical literal slot. -/
lemma row_true {k : ℕ} (f : Fin k→SourceSlot N→ℂ) (j : Fin k)
    (i : PairSlot (pairCount N.val)) :
    targetRows N f j (PhysicalPort.sameSlot N (OldPairedPort.pairToTrue N i)) =
      pairedRows N f j i := by
  simp [targetRows,pairedRows,OldPairedPort.pairToTrue]

lemma literal_slot_row (v : Component N→ℂ) :
    LiteralSlotSubstitution.slotSubst N (ExteriorAlgebra.ι ℂ v)=
      ExteriorAlgebra.ι ℂ (v ∘ PhysicalPort.sameSlot N) := by
  have hv : v=∑ i,v i • Pi.single i (1:ℂ) := by funext j; simp [Pi.single_apply]
  nth_rw 1 [hv]
  simp only [map_sum,map_smul]
  change ∑ i, v i • LiteralSlotSubstitution.slotSubst N (gen i) = _
  simp only [LiteralSlotSubstitution.slot_gen]
  change _=ExteriorAlgebra.ι ℂ _
  rw [←map_sum]
  congr 1
  funext j; simp [gen,Pi.single_apply,Function.comp_def]

/-- Native relabeling of any raw linear row, before the separate
color/seam map. -/
lemma carts_raw_row {a b : Type*} [Fintype a] [LinearOrder a]
    [Fintype b] [LinearOrder b] (e : a≃b) (J : Op a) (f : a→ℂ) (x : Wave a) :
    cartsL e (acts (RawExteriorMap.rawLinear J f) x)=
      acts (RawExteriorMap.rawLinear (portW e J) (f ∘ e.symm)) (cartsL e x) := by
  unfold RawExteriorMap.rawLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,act_sum,act_smul,map_sum,map_smul,
    OldPairedPort.carts_raw]
  apply Fintype.sum_equiv e
  intro i
  simp [Function.comp_def]

/-- All ordered raw words, keeping the actual row ordering. -/
lemma carts_ordered {a b : Type*} [Fintype a] [LinearOrder a]
    [Fintype b] [LinearOrder b] (e : a≃b) (J : Op a) (L : List (a→ℂ)) (x : Wave a) :
    cartsL e (acts ((L.map (RawExteriorMap.rawLinear J)).prod) x)=
      acts ((L.map (fun f => RawExteriorMap.rawLinear (portW e J) (f ∘ e.symm))).prod)
        (cartsL e x) := by
  induction L generalizing x with
  | nil=>simp
  | cons a L ih=>simp only [List.map_cons,List.prod_cons,act_mul,carts_raw_row,ih]

/-- Correct old source orientation, reference and occupied ket, then
actual literal relabeling. The result is the direct literal physical
Fock raw word, with no further i^k. The independent literal charge
sign has already canceled in LiteralWordOldFock.literal_word_old. -/
theorem literal_word_native (hEven : Even N.val)
    (hori : LiteralWordOldFock.MassOrientation N)
    (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U≠0)
    {k : ℕ} (f : Fin k→SourceSlot N→ℂ) :
    let J := PhysicalPort.targetPort (onSpin (N:=N) realForm)
    let P₀ := PhysicalPort.targetPort (ActualMarkedReceiver.literalPlus N)
    let P₁ := PhysicalPort.targetPort (ownerPi N U)
    let F := ExteriorAlgebra.ιMulti ℂ k (targetRows N f)
    ∃ hJ : Jᵀ= -J,
      Paper.berezin (Paper.gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U))*F) /
        massIntegral N = inner ℂ (filled P₀ J)
          (acts (RawExteriorMap.rawAlgebra J hJ (LiteralSlotSubstitution.slotSubst N F)) (filled P₁ J)) := by
  obtain ⟨L,hL⟩:=actual_occupied_paired_basis N β hc U hw
  let D := PairedRawAlgebraBridge.donor N
  let e := OldPairedPort.pairToTrue N
  let A := OldPairedPort.pairMatrixNative N (chirPlus N)
  let B := OldPairedPort.pairMatrixNative N (occupiedLinked N U)
  have hz := LiteralWordOldFock.literal_word_old N hEven hori β hc U hw L hL f
  rw [LiteralWordOldFock.oldFockRead] at hz
  rw [NativeReferenceBra.reference_bra_receiver _ _
    (PairedReferencePhase.transported_reference_phase _ _)] at hz
  rw [PairedRawAlgebraBridge.wave_field N,←ActualFilledKet.actual_filled_eq N β hc U hw L hL,
    ←PairedReferenceFilled.paired_ref_eq N] at hz
  -- In the same paired order the actual raw algebras now represent
  -- the two finite Grassmann coefficients. Relabel both filled
  -- vectors and each ordered row by e, using the same e.
  have hD := PairedRawAlgebraBridge.donor_skew N
  have hJ : (portW e D)ᵀ= -portW e D := by
    unfold portW; rw [Matrix.transpose_submatrix,hD,Matrix.neg_submatrix]
  have hJ' : (PhysicalPort.targetPort (onSpin (N:=N) realForm))ᵀ =
      -PhysicalPort.targetPort (onSpin realForm) := by
    rw [←OldPairedPort.port_J N]
    exact hJ
  refine ⟨hJ',?_⟩
  rw [hz]
  -- Convert the read to ordered products (all rows, including odd
  -- source and repeated rows). The true old-physical row identity
  -- `row_true` makes the row change exactly literal slotSubst.
  simp only [ExteriorAlgebra.ιMulti_apply,map_list_prod,List.map_ofFn,literal_slot_row]
  -- Exact native filled relabel on both projectors; actual
  -- owner/plus projections are idempotent and self-adjoint.
  have hA : IsStarProjection A := by
    rw [PairedReferenceFilled.plus_pair_projection]; exact cutM_idp _
  have hB : IsStarProjection B := by
    have h0:=occupied_projection N U ((Paper.wilsonFamily N β hc).regular U hw)
    constructor
    · unfold B OldPairedPort.pairMatrixNative
      rw [←Matrix.reindex_mul,h0.1]
    · unfold B OldPairedPort.pairMatrixNative
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_reindex,←Matrix.star_eq_conjTranspose,h0.2]
  rw [←OldPairedPort.port_J N,←PairedReferenceFilled.literal_ref_port N,←OldPairedPort.port_P N U,
    relabelF _ hD hA,relabelF _ hD hB,←OldPairedPort.carts_inner e]
  -- Remaining native replay: distribute the raw maps through the
  -- exterior iota, then use carts_ordered and row_true on each row.
  simp only [RawExteriorMap.rawAlgebra,ExteriorAlgebra.lift_ι_apply]
  rw [carts_ordered]
  congr 2
  apply congrArg List.ofFn
  funext j
  apply congrArg (RawExteriorMap.rawLinear (portW e D))
  funext i
  obtain ⟨p,rfl⟩:=e.surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply,←row_true N f j p]
  rfl

end Paper.LiteralPairedNativeRead

namespace Paper.LiteralPairedNativeRead
open YM.CF YM.CF.Fock YM.CF.Tulip
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation
open Matrix Complex
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
variable (N : ℕ+)

/-- The actual integrated source on all Grassmann marks, by linear
extension of the ordered word identity in the exact Paper model. -/
theorem literal_all_native (hEven : Even N.val)
    (hori : LiteralWordOldFock.MassOrientation N)
    (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U≠0)
    (F : Grassmann N) :
    let J := PhysicalPort.targetPort (onSpin (N:=N) realForm)
    let P₀ := PhysicalPort.targetPort (ActualMarkedReceiver.literalPlus N)
    let P₁ := PhysicalPort.targetPort (ownerPi N U)
    ∃ hJ : Jᵀ= -J,
      Paper.berezin (Paper.gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U))*F) /
        massIntegral N = inner ℂ (filled P₀ J)
          (acts (RawExteriorMap.rawAlgebra J hJ (LiteralSlotSubstitution.slotSubst N F)) (filled P₁ J)) := by
  let J := PhysicalPort.targetPort (onSpin (N:=N) realForm)
  let P₀ := PhysicalPort.targetPort (ActualMarkedReceiver.literalPlus N)
  let P₁ := PhysicalPort.targetPort (ownerPi N U)
  have hJ : Jᵀ= -J := by
    rw [←OldPairedPort.port_J N]
    unfold portW
    rw [Matrix.transpose_submatrix,PairedRawAlgebraBridge.donor_skew N,Matrix.neg_submatrix]
  refine ⟨hJ,?_⟩
  let G := gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U))
  let L : Grassmann N →ₗ[ℂ] ℂ :=
    (massIntegral N)⁻¹ • (berezin.comp (LinearMap.mulLeft ℂ G))
  let R : Grassmann N →ₗ[ℂ] ℂ :=
    (innerSL ℂ (filled P₀ J)).toLinearMap.comp
      ((LinearMap.flip (acts : FC (Single N)→ₗ[ℂ] Phys N→ₗ[ℂ] Phys N)) (filled P₁ J)).comp
      ((RawExteriorMap.rawAlgebra J hJ).toLinearMap.comp (LiteralSlotSubstitution.slotSubst N).toLinearMap)
  have he : L=R := by
    refine ExteriorAlgebra.lhom_ext fun k=>?_
    ext v
    let f : Fin k→SourceSlot N→ℂ := fun j p=>v j (slotEquiv N (targetCut N) p)
    have hf : targetRows N f=v := by
      funext j i
      unfold targetRows f
      rw [Equiv.apply_symm_apply]
    obtain ⟨hj,h⟩:=literal_word_native N hEven hori β hc U hw f
    rw [hf] at h
    simp only [LinearMap.compAlternatingMap_apply,L,R,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,LinearMap.smul_apply,LinearMap.mulLeft_apply,smul_eq_mul,
      LinearMap.flip_apply]
    rw [←div_eq_inv_mul]
    exact h
  have hh := congrArg (fun M : Grassmann N→ₗ[ℂ] ℂ=>M F) he
  simpa [L,R,div_eq_inv_mul] using hh

end Paper.LiteralPairedNativeRead
