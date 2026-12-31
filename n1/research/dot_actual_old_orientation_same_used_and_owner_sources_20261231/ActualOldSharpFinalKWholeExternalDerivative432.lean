import ActualOldSharpFinalKNestedReferenceProduct432

/-! The external complex derivative of the true ORIGINAL
selected final K roster, with one genuine key occurrence
and one actual failed p. Nodup on original keys matters.
No factor division at z=0 and no differentiation of
original numerical U, physical Ward hit, or K base. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (P:ActualOldMergedSelectedKRoster432 D K)

def actualOldSharpExternalWholeScalar432(η:ℝ)(z:ℂ)(U:Config n)
    (mark:Option (K×OldPlaquetteIndex n)):ℂ:=
  ∏i∈P.keys.toFinset,actualOldSharpExternalKMultiplier432 D P η z U mark i

theorem actualOldSharpExternalWholeMarkedEq432
    (η:ℝ)(z:ℂ)(U:Config n)(i:K)(hi:i∈P.keys)
    (p:OldPlaquetteIndex n):
    actualOldSharpExternalWholeScalar432 D P η z U (some (i,p))=
      (∏j∈P.keys.toFinset.erase i,actualOldSharpComplexFinalKScalar432 D P η z U j)*
        actualOldSharpComplexFinalKMarkedScalar432 D P η z U i p:=by
  unfold actualOldSharpExternalWholeScalar432
  rw [←Finset.mul_prod_erase _ _ (List.mem_toFinset.mpr hi),mul_comm]
  unfold actualOldSharpExternalKMultiplier432
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finset.ne_of_mem_erase hj]

/-- One actual derivative for each pair of true final K key
and its own genuine η-failed physical face. No absent
marked key or copied initial owner is counted. -/
theorem actualOldSharpExternalWholeScalarDerivative432
    (η:ℝ)(z:ℂ)(U:Config n):
    HasDerivAt (fun w=>actualOldSharpExternalWholeScalar432 D P η w U none)
      (∑i∈P.keys.toFinset,
        ∑p∈actualOldSharpFinalKMarkedFaces432 D P η U i,
          actualOldSharpExternalWholeScalar432 D P η z U (some (i,p))) z:=by
  have h:=HasDerivAt.fun_finsetProd (u:=P.keys.toFinset)
    (fun i _=>actualOldSharpComplexFinalKScalarDerivative432 D P η z U i)
  have he:(∑i∈P.keys.toFinset,
      (∏j∈P.keys.toFinset.erase i,actualOldSharpComplexFinalKScalar432 D P η z U j)*
      (∑p∈actualOldSharpFinalKMarkedFaces432 D P η U i,
        actualOldSharpComplexFinalKMarkedScalar432 D P η z U i p))=
    ∑i∈P.keys.toFinset,
      ∑p∈actualOldSharpFinalKMarkedFaces432 D P η U i,
        actualOldSharpExternalWholeScalar432 D P η z U (some (i,p)):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact (actualOldSharpExternalWholeMarkedEq432 D P η z U i
      (List.mem_toFinset.mp hi) p).symm
  simpa only [actualOldSharpExternalWholeScalar432,actualOldSharpExternalKMultiplier432,
    smul_eq_mul,he] using h

section Exterior
variable [LinearOrder (SignedSlot (Slot n))]

private theorem actualOldSharpOrderedCentralWhole432
    (s:K→ℂ)(B:K→OldInheritedExt432 n)(is:List K):
    (is.map (fun i=>s i • B i)).prod=(is.map s).prod • (is.map B).prod:=by
  induction is with
  | nil=>simp
  | cons i is ih=>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem actualOldSharpExternalWholeValue432
    (η:ℝ)(z:ℂ)(U:Config n)(B:K→OldInheritedExt432 n)
    (mark:Option (K×OldPlaquetteIndex n)):
    (P.keys.map (fun i=>actualOldSharpExternalKMultiplier432 D P η z U mark i • B i)).prod=
      actualOldSharpExternalWholeScalar432 D P η z U mark • (P.keys.map B).prod:=by
  rw [actualOldSharpOrderedCentralWhole432]
  unfold actualOldSharpExternalWholeScalar432
  rw [Finset.prod_list_toFinset _ P.nodup]

/-- Actual output coefficient derivative at the SAME whole
original ordered K exterior base. Each term on RHS is
one true selected final K key with its own one physical
mark, the same complete base B held as external w varies. -/
theorem actualOldSharpExternalWholeBasisDerivative432
    (η:ℝ)(z:ℂ)(U:Config n)(B:K→OldInheritedExt432 n)
    (A:Finset (SignedSlot (Slot n))):
    HasDerivAt (fun w=>actualOutputCoefficient A
      (P.keys.map (fun i=>actualOldSharpExternalKMultiplier432 D P η w U none i • B i)).prod)
      (∑i∈P.keys.toFinset,
        ∑p∈actualOldSharpFinalKMarkedFaces432 D P η U i,
          actualOutputCoefficient A
            (P.keys.map (fun j=>actualOldSharpExternalKMultiplier432 D P η z U
              (some (i,p)) j • B j)).prod) z:=by
  simp_rw [actualOldSharpExternalWholeValue432,actualOutputCoefficient_smul,smul_eq_mul]
  simp_rw [←Finset.sum_mul]
  exact (actualOldSharpExternalWholeScalarDerivative432 D P η z U).mul_const _

end Exterior
end
end Step17Source.Occupied.Marked
