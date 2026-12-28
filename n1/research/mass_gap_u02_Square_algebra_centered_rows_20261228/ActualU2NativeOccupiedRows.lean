import XuGap.ActualU2NativeRawOccupiedIdentity
import XuGap.ActualU2FinitePairWickInverse
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
namespace XuGap.ActualU2NativeOccupiedRows
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2NativeParticleHole ActualU2AdmittedSkew
open ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2NativeTopOrientation ActualU2TopReferenceVacuum
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge ActualU2NativeOccupiedWard
open ActualU2NativeOccupiedTransport ActualU2PairWardTransfer ActualU2GaussianIntegralRead ActualU2ExteriorBerezin
open ActualU2NativeRawOccupiedIdentity ActualU2SourceRank ActualU2OccupiedFunctionalWard
open ActualU2PairedTopRecursion ActualU2ActualParticleHoleWick ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation
open ActualU2CenteredWickInverse ActualU2FinitePairWickInverse
variable {n:ℕ} [NeZero n]
theorem gaussian_all_rank_read {N k m:ℕ} (hN:N=2*m)
    (A:Matrix (Fin N) (Fin N) ℂ) (f:Fin k→Fin N→ℂ):
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ k f)=orderedWord N k A f := by
  by_cases h:k≤N ∧ (N-k)%2=0
  · obtain ⟨r,hr⟩:∃r:ℕ,N=k+r*2:=⟨(N-k)/2,by omega⟩
    have hm:r≤m:=by omega
    clear hN h
    subst N
    exact gaussian_read_valid k r m hm A f
  · exact gaussian_read_invalid A f h
theorem raw_native_flat_rows (g:Geometry) [NeZero g.n] (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (L:List (Euc g.n×Euc g.n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    {k:ℕ} (f:Fin k→Fin (pairCount g.n*2)→ℂ):
    rawFunctional (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n)) (pairWedge (pairedColumns L))
      (ExteriorAlgebra.ιMulti ℂ k ((flattenToPair (pairCount g.n)) ∘ f))=
      orderedWord (pairCount g.n*2) k (nativeFlatMatrix (charge*overlap U)) f := by
  have hh:=congrArg (fun F=>F (ExteriorAlgebra.ιMulti ℂ k f)) (native_raw_occupied_equals_gaussian g β U h L hL)
  simp only [rawFunctionalFlat,LinearMap.comp_apply,AlgHom.toLinearMap_apply] at hh
  rw [ExteriorAlgebra.map_apply_ιMulti,gaussian_all_rank_read (Nat.mul_comm (pairCount g.n) 2)] at hh
  exact hh
theorem orderedWord_dimension_cast {R N k:ℕ} (h:R=N) (A:Matrix (Fin R) (Fin R) ℂ) (f:Fin k→Fin R→ℂ):
    orderedWord N k (Matrix.reindex (finCongr h) (finCongr h) A) (fun j i=>f j ((finCongr h).symm i))=orderedWord R k A f := by
  subst N
  simp [finCongr]
theorem flat_native_matrix_cast (A:Op n):
    Matrix.reindex (finCongr (pairCount_twice n)) (finCongr (pairCount_twice n)) (nativeFlatMatrix A)=
      (orderedMatrix A).submatrix (chargePairPerm n) (chargePairPerm n) := by
  ext i j
  simp [nativeFlatMatrix,nativeFlatOrder,chargePairPerm,pairCanonical,orderedMatrix,Matrix.reindex_apply,Matrix.submatrix_apply]
theorem original_to_paired_word {k:ℕ} (A:Op n) (f:Fin k→Fin (slotCount n)→ℂ):
    orderedWord (pairCount n*2) k (nativeFlatMatrix A)
      (fun j i=>f j (slotOrder n (nativeFlatOrder n i)))=orderedWord (slotCount n) k (orderedMatrix A) f := by
  let π:=chargePairPerm n
  let T:Matrix (Fin (slotCount n)) (Fin (slotCount n)) ℂ:=(π⁻¹).permMatrix ℂ
  have hd:T.det=1 := by
    unfold T π
    rw [Matrix.det_permutation,map_inv,chargePairPerm_even,inv_one]
    norm_num
  have ha:Tᵀ*orderedMatrix A*T=(orderedMatrix A).submatrix π π := by
    unfold T
    rw [Matrix.transpose_permMatrix,inv_inv,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have hf:(fun j=>f j ᵥ* T)=fun j i=>f j (π i) := by
    funext j i
    simp only [Matrix.vecMul,dotProduct,T,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_def,Option.some.injEq]
    change (∑ x,f j x*(if π.symm x=i then 1 else 0))=f j (π i)
    have hh (x:Fin (slotCount n)) : π.symm x=i ↔ x=π i := by
      constructor
      · intro e; rw [←e,Equiv.apply_symm_apply]
      · intro e; rw [e,Equiv.symm_apply_apply]
    simp [hh,mul_ite]
  have hc:=orderedWord_all_rank_congr (slotCount n) k (orderedMatrix A) T f
  rw [hd,one_mul,ha,hf] at hc
  have hh:=orderedWord_dimension_cast (pairCount_twice n) (nativeFlatMatrix A) (fun j i=>f j (slotOrder n (nativeFlatOrder n i)))
  rw [flat_native_matrix_cast] at hh
  have hrow:(fun j i=>f j (slotOrder n (nativeFlatOrder n ((finCongr (pairCount_twice n)).symm i))))=
      fun j i=>f j (π i) := by
    funext j i
    simp [π,chargePairPerm,pairCanonical,nativeFlatOrder]
  rw [hrow,hc] at hh
  exact hh.symm
theorem native_original_raw_rows (g:Geometry) [NeZero g.n] (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (L:List (Euc g.n×Euc g.n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    {k:ℕ} (f:Fin k→Fin (slotCount g.n)→ℂ):
    rawFunctional (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n)) (pairWedge (pairedColumns L))
      (ExteriorAlgebra.ιMulti ℂ k (fun j i=>f j (slotOrder g.n (pairToSlot g.n i))))=
      orderedWord (slotCount g.n) k (orderedMatrix (majoranaMatrix U 0)) f := by
  have hh:=raw_native_flat_rows g β U h L hL (fun j i=>f j (slotOrder g.n (nativeFlatOrder g.n i)))
  rw [original_to_paired_word] at hh
  have he: ((flattenToPair (pairCount g.n)) ∘ (fun j i=>f j (slotOrder g.n (nativeFlatOrder g.n i))))=
      fun j i=>f j (slotOrder g.n (pairToSlot g.n i)) := by
    funext j i
    change f j (slotOrder g.n (nativeFlatOrder g.n (finProdFinEquiv i)))=_
    simp [nativeFlatOrder]
  rw [he] at hh
  simpa [majoranaMatrix,massive] using hh
#print axioms gaussian_all_rank_read
#print axioms raw_native_flat_rows
#print axioms orderedWord_dimension_cast
#print axioms flat_native_matrix_cast
#print axioms original_to_paired_word
#print axioms native_original_raw_rows
end
end XuGap.ActualU2NativeOccupiedRows
