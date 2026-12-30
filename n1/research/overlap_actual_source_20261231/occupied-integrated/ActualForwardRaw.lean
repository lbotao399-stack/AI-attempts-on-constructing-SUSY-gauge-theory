import ActualOccupiedIntegral

/-! Exact original raw physical forward-order i^k convention from the
historical reverse representation: reverse is a genuine exterior CAR
sign; odd raw coefficients vanish by even top degree. Not an assertion
that arbitrary higher centered products have no joined contacts. -/
namespace Step17Source.Occupied.NativePair
noncomputable section
open Matrix Complex
open scoped BigOperators
open CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2ActualParticleHoleWick XuGap.ActualU2PairedTopRecursion
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2TopReferenceVacuum
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex

section ExteriorSigns
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem exterior_move_right {k : ℕ} (v : Fin k→V) (w : V) :
    ExteriorAlgebra.ιMulti ℂ k v * ExteriorAlgebra.ι ℂ w =
      (-1:ℂ)^k • (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ιMulti ℂ k v) := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,mul_assoc,ih (Matrix.vecTail v),mul_smul_comm,←mul_assoc]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) (v 0) w),
      neg_mul,smul_neg,pow_succ]
    simp [mul_assoc,neg_smul]

def reversalPhase : ℕ → ℂ
  | 0 => 1
  | k+1 => reversalPhase k * (-1:ℂ)^k

theorem reversalPhase_ne (k : ℕ) : reversalPhase k ≠ 0 := by
  induction k with
  | zero => simp [reversalPhase]
  | succ k ih =>
    rw [reversalPhase]
    exact mul_ne_zero ih (pow_ne_zero _ (by norm_num))

theorem reversalPhase_two (k : ℕ) : reversalPhase (k+2) = -reversalPhase k := by
  rw [show k+2=(k+1)+1 by omega,reversalPhase,reversalPhase,mul_assoc,←pow_add,
    show k+(k+1)=2*k+1 by omega,pow_succ,pow_mul]
  norm_num

theorem reversalPhase_even (r : ℕ) : reversalPhase (2*r) = I^(2*r) := by
  induction r with
  | zero => simp [reversalPhase]
  | succ r ih =>
    rw [Nat.mul_succ,reversalPhase_two,ih,pow_add,Complex.I_sq,mul_neg_one]

theorem exterior_reverse_phase {k : ℕ} (v : Fin k→V) :
    reverse (ExteriorAlgebra.ιMulti ℂ k v) =
      reversalPhase k • ExteriorAlgebra.ιMulti ℂ k v := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply,reversalPhase]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,reverse.map_mul,reverse_ι,ih (Matrix.vecTail v),
      smul_mul_assoc,exterior_move_right,smul_smul,reversalPhase]

end ExteriorSigns

variable (N : ℕ+)

/-- Actual physical forward raw field matrix element. The original
convention factor I^k is established rather than fitted: even words
by exact reversal, odd words by the zero literal ordered coefficient
and nonzero reversal sign. Applies to the same actual GoodPairs frame
and same reference/vacuum as the centered pair theorem. -/
theorem original_raw_forward_matrix_element (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L:List (Euc N×Euc N)) (hL:GoodPairs (antiunitary N) (occupiedRange N U) L)
    {k : ℕ} (f : Fin k → Slot N.val → ℂ) :
    fieldWord (linkedConfig N U) masslessTuning k f =
      Complex.I^k * pairedReferenceBra (nativePlus N.val)
        (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
        (fieldExterior (nativePlus N.val) (ExteriorAlgebra.ιMulti ℂ k (pairedRows N f))
          (pairWedge (pairedColumns N L))) := by
  have e := original_raw_matrix_element N hEven β hc U hw L hL f
  rw [exterior_reverse_phase,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul] at e
  by_cases hk : Even k
  · obtain ⟨r,hr⟩:=hk
    have hh:k=2*r := by omega
    have hp : reversalPhase k = I^k := by rw [hh,reversalPhase_even]
    rw [hp] at e
    exact e
  · have hinvalid : ¬(k≤slotCount N.val ∧ (slotCount N.val-k)%2=0) := by
      intro h
      have hh:slotCount N.val=2*(6*N.val^4) := by rw [slotCount_eq]; ring
      have hr : k+2*((slotCount N.val-k)/2)=slotCount N.val := by omega
      apply hk
      refine ⟨6*N.val^4-(slotCount N.val-k)/2,?_⟩
      omega
    have hz : fieldWord (linkedConfig N U) masslessTuning k f=0 := by
      unfold fieldWord
      exact Flat.source_word_invalid _ _ _ _ hinvalid
    rw [hz] at e
    have h0 := (mul_eq_zero.mp e.symm).resolve_left (reversalPhase_ne k)
    rw [hz,h0,mul_zero]

/-- FieldExterior in that forward word is exactly the ordered CAR-product
of original physical raw fieldLinear operators. No commutative product
is substituted for noncommuting fields. -/
theorem physical_raw_product {k : ℕ} (f : Fin k→PVec (pairCount N.val)) :
    fieldExterior (nativePlus N.val) (ExteriorAlgebra.ιMulti ℂ k f) =
      (List.ofFn fun j=>fieldLinear (nativePlus N.val) (f j)).prod := by
  rw [ExteriorAlgebra.ιMulti_apply,map_list_prod,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp [Function.comp_apply,fieldExterior]

end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.exterior_move_right
#print axioms Step17Source.Occupied.NativePair.reversalPhase_ne
#print axioms Step17Source.Occupied.NativePair.reversalPhase_even
#print axioms Step17Source.Occupied.NativePair.exterior_reverse_phase
#print axioms Step17Source.Occupied.NativePair.original_raw_forward_matrix_element
#print axioms Step17Source.Occupied.NativePair.physical_raw_product
