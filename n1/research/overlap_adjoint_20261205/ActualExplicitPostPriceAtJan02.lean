import ActualOldSelectedGraphScalarBasisPrice432

/-! Literal original post-role basis price induction, restricted
to the actual physical chart point. The proof is identical to
the original receiver; a protected cap need not hold at all z. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickOrderedRecords851
open scoped Matrix BigOperators
noncomputable section
variable {G Chart:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:ActualHeldPathFamily Chart G G)

theorem actualExplicitPostRolePriceAtJan02
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)
    (sp:ActualClosedScalarKey SLog.shape→ℝ)(z:Chart)
    (hd:∀r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (k:ActualOldSelectedPostRole432 D SLog)(B:Finset (EndLabel G)):
    ‖actualOutputCoefficient B (actualOldSelectedPostRoleValue432 D SLog h z k)‖≤
      actualOldSelectedPostRolePrice432 D SLog h dp sp k B:=by
  rcases k with _| (r|r)
  · rfl
  · simp only [actualOldSelectedPostRoleValue432,actualOldSelectedPostRolePrice432,
      actualPostGraphWeightedOccurrence,map_smul,smul_eq_mul,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd r) (sq_nonneg h)) (norm_nonneg _)
  · simp only [actualOldSelectedPostRoleValue432,actualOldSelectedPostRolePrice432,
      actualClosedScalarOccurrence,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hs r) (norm_nonneg _)

theorem actualExplicitPostBasisPriceAtJan02
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)
    (sp:ActualClosedScalarKey SLog.shape→ℝ)(z:Chart)
    (hd:∀r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (keys:List (ActualOldSelectedPostRole432 D SLog))(B:Finset (EndLabel G)):
    ‖actualOutputCoefficient B
      ((keys.map (actualOldSelectedPostRoleValue432 D SLog h z)).prod)‖≤
      actualOldSelectedPostBasisPrice432 D SLog h dp sp keys B:=by
  induction keys generalizing B with
  | nil=>simp [actualOldSelectedPostBasisPrice432]
  | cons k ks ih=>
    simp only [List.map_cons,List.prod_cons,actualOldSelectedPostBasisPrice432]
    exact actualOldPositiveExteriorBasisProduct_bound432 _ _ _ _
      (actualExplicitPostRolePriceAtJan02 D SLog h dp sp z hd hs k) ih B
/-- Original fixed-point post mass uses exactly the ordered
role total prices. The entire canonical output basis is summed,
not bounded per output and multiplied by its cardinality. -/
theorem actualExplicitPostBasisPriceAtMassJan02
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)
    (sp:ActualClosedScalarKey SLog.shape→ℝ)(z:Chart)
    (hd:∀r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (keys:List (ActualOldSelectedPostRole432 D SLog)):
    (∑B:Finset (EndLabel G),actualOldSelectedPostBasisPrice432 D SLog h dp sp keys B)≤
      (keys.map (actualOldSelectedPostRoleTotalPrice432 D SLog h dp sp)).prod:=by
  induction keys with
  | nil=>
    simp only [actualOldSelectedPostBasisPrice432,List.map_nil,List.prod_nil]
    exact le_of_eq (actualPostWickL1_one (G:=G))
  | cons k ks ih=>
    simp only [actualOldSelectedPostBasisPrice432,List.map_cons,List.prod_cons]
    have hk:∀B,0≤actualOldSelectedPostRolePrice432 D SLog h dp sp k B:=
      fun B=>(norm_nonneg _).trans (actualExplicitPostRolePriceAtJan02 D SLog h dp sp z hd hs k B)
    have hks:∀B,0≤actualOldSelectedPostBasisPrice432 D SLog h dp sp ks B:=
      fun B=>(norm_nonneg _).trans (actualExplicitPostBasisPriceAtJan02 D SLog h dp sp z hd hs ks B)
    have hkm:=actualOldSelectedPostRolePrice_mass432 D SLog h dp sp
      (fun r=>(norm_nonneg _).trans (hd r)) (fun r=>(norm_nonneg _).trans (hs r)) k
    exact (actualOldPositiveExteriorBasisProduct_mass432 _ _ hk hks).trans
      (mul_le_mul hkm ih (Finset.sum_nonneg fun _ _=>hks _)
        ((Finset.sum_nonneg fun _ _=>hk _).trans hkm))

end
end Step17Source.Occupied.Marked
