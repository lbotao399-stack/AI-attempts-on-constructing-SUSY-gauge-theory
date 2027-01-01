import NativeOccupiedCoefficient

/-! Degree-two physical centered pair in the same actual occupied ket and
same reference bra. The local contact is the original reversed charge;
using the historical Wick identity, its subtraction cancels exactly,
leaving the actual ordered X row with i². -/
namespace Step17Source.Occupied.NativePair
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2FieldColumn
open XuGap.ActualU2ActualParticleHoleWick XuGap.ActualU2PhysicalTopFunctional
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum XuGap.ActualU2ReferenceBra
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation
open Step17Source.Bilinear
open CliffordAlgebra
variable (N : ℕ+)

/-- Exact physical contact in the historical paired row convention.
C_o^{-1}(p,q)=C_o(q,p), and the local coefficient is the original one
used in the actual centered target polynomial. -/
theorem native_contact_pair (i j : PairSlot (pairCount N.val)) :
    contactB (nativePlus N.val) (basisVec i) (basisVec j) =
      (charge : Op N.val) (pairToSlot N.val j) (pairToSlot N.val i) := by
  rw [charge_eq N,Matrix.neg_apply,Matrix.mul_apply,
    Finset.sum_eq_single (pairToSlot N.val i)]
  · rw [native_pair_chir_diagonal,native_pairJ_entry N,contactB_basis_proj,
      LinearMap.smul_apply,LinearMap.proj_apply]
    rcases i with ⟨a,b⟩
    rcases j with ⟨d,e⟩
    by_cases h:a=d
    · subst d
      fin_cases b <;> fin_cases e <;> simp [basisVec,pairMatrix,partner,pairSign]
    · simp [basisVec,pairMatrix,partner,pairSign,h,Ne.symm h]
  · intro z _ hz
    rw [chir_offdiag N _ _ hz,mul_zero]
  · simp

def targetPairIndex (p : Paper.Component N) : PairSlot (pairCount N.val) :=
  (pairToSlot N.val).symm ((slotEquiv N (targetCut N)).symm p)

theorem pairRows_eq (p q : Paper.Component N) :
    pairedRows N (linkedPairRows N p q) =
      ![basisVec (targetPairIndex N p),basisVec (targetPairIndex N q)] := by
  funext k i
  fin_cases k
  · change (Pi.single ((slotEquiv N (targetCut N)).symm p) (1:ℂ) : SourceSlot N→ℂ) (pairToSlot N.val i) =
      (Pi.single (targetPairIndex N p) (1:ℂ) : PVec (pairCount N.val)) i
    simp only [Pi.single_apply]
    congr 1
    apply propext
    exact ⟨fun e=>by unfold targetPairIndex; rw [←e,Equiv.symm_apply_apply],
      fun e=>by rw [e]; unfold targetPairIndex; rw [Equiv.apply_symm_apply]⟩
  · change (Pi.single ((slotEquiv N (targetCut N)).symm q) (1:ℂ) : SourceSlot N→ℂ) (pairToSlot N.val i) =
      (Pi.single (targetPairIndex N q) (1:ℂ) : PVec (pairCount N.val)) i
    simp only [Pi.single_apply]
    congr 1
    apply propext
    exact ⟨fun e=>by unfold targetPairIndex; rw [←e,Equiv.symm_apply_apply],
      fun e=>by rw [e]; unfold targetPairIndex; rw [Equiv.apply_symm_apply]⟩

theorem pairContact_eq (p q : Paper.Component N) :
    pairContact p q =
      contactB (nativePlus N.val) (basisVec (targetPairIndex N p)) (basisVec (targetPairIndex N q)) := by
  rw [native_contact_pair N]
  simpa only [targetPairIndex,Equiv.apply_symm_apply] using contact_reindex N p q

theorem iMulti_pair (v w : PVec (pairCount N.val)) :
    ExteriorAlgebra.ιMulti ℂ 2 ![v,w] =
      ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w := by
  simp [ExteriorAlgebra.ιMulti_apply]

/-- Exact two-slot normal ordering on any ket, before integrating any gauge
law. Two physical raw fields read X in reverse order minus B times vacuum. -/
theorem raw_pair_normal_order {p K : ℕ} (plus : Fin p→Bool)
    (e : Fin K ≃ PlusSlot plus) (ψ : PFock p) (v w : PVec p) :
    pairedReferenceBra plus e (fieldExterior plus
      (reverse (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w)) ψ) =
      pairedReferenceBra plus e (xLinear plus w (xLinear plus v ψ)) -
      contactB plus v w * pairedReferenceBra plus e ψ := by
  rw [actual_pair_wick_all_degrees,changeForm_ι_mul_ι]
  simp only [map_sub,reverse.map_mul,reverse_ι,map_mul,Module.End.mul_apply,
    reverse.commutes,(xExterior plus).commutes,xExterior_generator,
    LinearMap.sub_apply]
  congr 1
  simp [Algebra.algebraMap_eq_smul_one]

/-- The physical centered X pair has the original ordered p,q convention.
The reversed algebraic read contributes i² = −1 by the exact CAR. -/
theorem centered_pair_order_phase {p K : ℕ} (plus : Fin p→Bool)
    (e : Fin K ≃ PlusSlot plus) (ψ : PFock p) (v w : PVec p) :
    pairedReferenceBra plus e (xLinear plus w (xLinear plus v ψ)) =
      Complex.I^2 * pairedReferenceBra plus e (xLinear plus v (xLinear plus w ψ)) := by
  have h:=congrArg (fun a:PEnd p=>a ψ) (xx_linear_anti plus v w)
  change xLinear plus v (xLinear plus w ψ)+xLinear plus w (xLinear plus v ψ)=0 at h
  rw [eq_neg_of_add_eq_zero_right h,map_neg,Complex.I_sq,neg_one_mul]

/-- Actual local centered pair is the original physical X-insertion
matrix element, with exact i² sign and SAME gauge-independent reference
and paired occupied ket as the vacuum. All occupied ranks, any p,q,
including repeated slots, no D inverse and no sectorwise division. -/
theorem original_centered_pair_matrix_element (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : List (Euc N×Euc N)) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (p q : Paper.Component N) :
    linkedCenteredPairRead N U p q =
      Complex.I^2 * pairedReferenceBra (nativePlus N.val)
        (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
        (xLinear (nativePlus N.val) (basisVec (targetPairIndex N p))
          (xLinear (nativePlus N.val) (basisVec (targetPairIndex N q)) (pairWedge (pairedColumns N L)))) := by
  unfold linkedCenteredPairRead linkedRead linkedVacuumRead
  rw [original_raw_matrix_element N hEven β hc U hw L hL,
    original_vacuum_matrix_element N hEven β hc U hw L hL,pairRows_eq,iMulti_pair,
    raw_pair_normal_order,pairContact_eq,sub_add_cancel,centered_pair_order_phase]

end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.native_contact_pair
#print axioms Step17Source.Occupied.NativePair.pairRows_eq
#print axioms Step17Source.Occupied.NativePair.pairContact_eq
#print axioms Step17Source.Occupied.NativePair.raw_pair_normal_order
#print axioms Step17Source.Occupied.NativePair.centered_pair_order_phase
#print axioms Step17Source.Occupied.NativePair.original_centered_pair_matrix_element
