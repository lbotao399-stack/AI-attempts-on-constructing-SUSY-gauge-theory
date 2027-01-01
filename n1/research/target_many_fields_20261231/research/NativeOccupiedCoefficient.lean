import NativeLinkedRaw
import ActualLinkedIntegral

/-! The historical paired-order raw occupied functional is a genuine
matrix element on the actual paired wedge, and equals the original
lex-ordered source coefficient, with exact fixed orientation. -/
namespace Step17Source.Occupied.NativePair
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
open Equiv Equiv.Perm
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2ExteriorBerezin XuGap.ActualU2GaussianIntegralRead
open XuGap.ActualU2PairParticleHole XuGap.ActualU2PairWardTransfer
open XuGap.ActualU2OccupiedFunctionalWard XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ReferenceBra
open XuGap.ActualU2PhysicalTopFunctional XuGap.ActualU2TopReferenceVacuum
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex

/-- Original literal permutation formula is invariant under an even
slot reorder, for every possible degree (including invalid ones). -/
theorem orderedWord_even_reindex {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin k → Fin n → ℂ) (π : Equiv.Perm (Fin n)) (hp : sign π=1) :
    orderedWord n k (A.submatrix π π) (fun j i=>f j (π i))=orderedWord n k A f := by
  by_cases h:k≤n ∧ (n-k)%2=0
  · obtain ⟨r,hr⟩ : ∃ r:ℕ,n=k+r*2 := ⟨(n-k)/2,by omega⟩
    subst n
    rw [Flat.orderedWord_sum,Flat.orderedWord_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft π)
    intro σ
    rw [show (Equiv.mulLeft π) σ = π * σ from rfl]
    simp only [Matrix.submatrix_apply,Equiv.Perm.mul_apply,Equiv.Perm.sign_mul,hp,one_mul]
  · rw [Flat.source_word_invalid _ _ _ _ h,Flat.source_word_invalid _ _ _ _ h]

theorem orderedWord_cast_even {n m k : ℕ} (h:n=m) (A : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin k → Fin m → ℂ) (π : Equiv.Perm (Fin m)) (hp : sign π=1) :
    orderedWord n k (A.submatrix (fun i=>π (finCongr h i)) (fun i=>π (finCongr h i)))
      (fun j i=>f j (π (finCongr h i))) = orderedWord m k A f := by
  subst m
  exact orderedWord_even_reindex A f π hp

variable (N : ℕ+)

theorem nativeFlatOrder_lex (i : Fin (pairCount N.val*2)) :
    slotOrder N.val (nativeFlatOrder N i) =
      chargePairPerm N.val (finCongr (pairCount_twice N.val) i) := by
  simp [chargePairPerm,pairCanonical,nativeFlatOrder]

def pairedRows {k : ℕ} (f : Fin k → Slot N.val → ℂ) : Fin k → PVec (pairCount N.val) :=
  fun j i => f j (pairToSlot N.val i)

theorem paired_matrix_orderedWord (A : Op N.val) {k : ℕ} (f : Fin k → Slot N.val → ℂ) :
    orderedWord (pairCount N.val*2) k (nativeFlatMatrix N A) (fun j i=>f j (nativeFlatOrder N i)) =
      orderedWord (slotCount N.val) k (orderedMatrix A) (fun j i=>f j ((slotOrder N.val).symm i)) := by
  have h := orderedWord_cast_even (pairCount_twice N.val) (orderedMatrix A)
    (fun j i=>f j ((slotOrder N.val).symm i)) (chargePairPerm N.val) (chargePairPerm_even N.val)
  have hm : nativeFlatMatrix N A = (orderedMatrix A).submatrix
      (fun i=>chargePairPerm N.val (finCongr (pairCount_twice N.val) i))
      (fun i=>chargePairPerm N.val (finCongr (pairCount_twice N.val) i)) := by
    ext i j
    simp only [nativeFlatMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,orderedMatrix,
      ←nativeFlatOrder_lex,Equiv.symm_apply_apply]
  have hf : (fun j i=>f j (nativeFlatOrder N i)) = fun j i =>
      f j ((slotOrder N.val).symm (chargePairPerm N.val (finCongr (pairCount_twice N.val) i))) := by
    funext j i
    rw [← nativeFlatOrder_lex,Equiv.symm_apply_apply]
  rw [hm,hf,h]

/-- m is the complete half-dimension Gaussian truncation in the
historical native Ward theorem, still sufficient for every source degree. -/
theorem gaussian_read_half {m k : ℕ} (A : Matrix (Fin (m*2)) (Fin (m*2)) ℂ)
    (f : Fin k → Fin (m*2) → ℂ) :
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ k f)=orderedWord (m*2) k A f := by
  by_cases h : k ≤ m * 2 ∧ (m * 2 - k) % 2 = 0
  · let r := (m*2-k)/2
    have e : k+r*2=m*2 := by dsimp [r]; omega
    have hr : r ≤ m := by dsimp [r]; omega
    have general (n : ℕ) (hn:n=k+r*2) (B : Matrix (Fin n) (Fin n) ℂ)
        (g : Fin k → Fin n → ℂ) :
        gaussianIntegralAt B m (ExteriorAlgebra.ιMulti ℂ k g)=orderedWord n k B g := by
      subst n
      exact gaussian_read_valid k r m hr B g
    exact general (m*2) e.symm A f
  · exact gaussian_read_invalid A f h

/-- Exact original lex-ordered fieldWord read as the historical occupied
paired bra applied to the raw field exterior representation, in the
historical reversal convention. Unit top normalization of this functional
is proved, not assumed or fitted per source. -/
theorem original_raw_matrix_element (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L:List (Euc N×Euc N)) (hL:GoodPairs (antiunitary N) (occupiedRange N U) L)
    {k : ℕ} (f : Fin k → Slot N.val → ℂ) :
    fieldWord (linkedConfig N U) masslessTuning k f =
      pairedReferenceBra (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
        (fieldExterior (nativePlus N.val) (CliffordAlgebra.reverse (ExteriorAlgebra.ιMulti ℂ k (pairedRows N f)))
          (pairWedge (pairedColumns N L))) := by
  let A : Op N.val := charge * overlap (linkedConfig N U)
  let w : Ext (pairCount N.val*2) := ExteriorAlgebra.ιMulti ℂ k (fun j i=>f j (nativeFlatOrder N i))
  let R := rawFunctionalFlat (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
    (pairWedge (pairedColumns N L))
  have e : R w = fieldWord (linkedConfig N U) masslessTuning k f := by
    change rawFunctionalFlat _ _ _ w = _
    rw [actual_raw_occupied_equals_gaussian N hEven β hc U hw L hL]
    change gaussianIntegralAt (nativeFlatMatrix N A) (pairCount N.val) w = _
    rw [gaussian_read_half,paired_matrix_orderedWord]
    unfold fieldWord A
    rw [majoranaMatrix,massive_zero]
  rw [←e]
  change rawFunctionalFlat _ _ _ w = _
  unfold rawFunctionalFlat w
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,ExteriorAlgebra.map_apply_ιMulti]
  have hrows : (flattenToPair (pairCount N.val)) ∘ (fun j i=>f j (nativeFlatOrder N i)) = pairedRows N f := by
    funext j i
    change f j (nativeFlatOrder N (finProdFinEquiv i))=f j (pairToSlot N.val i)
    simp [nativeFlatOrder]
  rw [hrows]
  rfl

/-- Same paired reference and paired ket realize the exact vacuum as
well, not a separately normalized raw insertion. -/
theorem original_vacuum_matrix_element (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L:List (Euc N×Euc N)) (hL:GoodPairs (antiunitary N) (occupiedRange N U) L) :
    vacuum (linkedConfig N U) masslessTuning =
      pairedReferenceBra (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
        (pairWedge (pairedColumns N L)) := by
  have e := original_raw_matrix_element N hEven β hc U hw L hL (k:=0) (fun j=>Fin.elim0 j)
  rw [fieldWord_empty] at e
  simpa [ExteriorAlgebra.ιMulti_apply] using e

end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.orderedWord_even_reindex
#print axioms Step17Source.Occupied.NativePair.nativeFlatOrder_lex
#print axioms Step17Source.Occupied.NativePair.paired_matrix_orderedWord
#print axioms Step17Source.Occupied.NativePair.gaussian_read_half
#print axioms Step17Source.Occupied.NativePair.original_raw_matrix_element
#print axioms Step17Source.Occupied.NativePair.original_vacuum_matrix_element
