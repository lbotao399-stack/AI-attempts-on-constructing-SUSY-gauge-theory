import ActualOldSelectedGraphScalarBasisPrice432
import ActualExplicitSelectedWickScoreMassJan02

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

/-- Weighted mass on the ORIGINAL physical h=1 post product.
A graph occurrence pays exactly two exterior generators; scalar
and identity pay none. Collisions have zero canonical mass. -/
theorem actualExplicitPostRoleWeightedMassJan02
    (ρ:ℝ)(hρ:0≤ρ)(dp:ActualPostGraphKey D.shape→ℝ)
    (sp:ActualClosedScalarKey SLog.shape→ℝ)
    (hd:∀r,0≤dp r)(hs:∀r,0≤sp r)
    (k:ActualOldSelectedPostRole432 D SLog):
    (∑B:Finset (EndLabel G),ρ^B.card*
      actualOldSelectedPostRolePrice432 D SLog 1 dp sp k B)≤
    actualOldSelectedPostRoleTotalPrice432 D SLog ρ dp sp k:=by
  rcases k with _| (r|r)
  · simpa [actualOldSelectedPostRolePrice432,actualOldSelectedPostRoleTotalPrice432,
      openProduct] using
      (XuGap.ActualWickGeneratedBase851.actualExplicitCanonicalOpenWeightedMassJan02
        ρ hρ ([]:List (EndLabel G)))
  · simp only [actualOldSelectedPostRolePrice432,actualOldSelectedPostRoleTotalPrice432,
      one_pow,one_mul]
    calc
      _ = dp r*(∑B:Finset (EndLabel G),ρ^B.card*
        ‖actualOutputCoefficient B
          (openProduct (signedBasis (EndLabel G)) [.inl r.1,.inr r.2.1])‖):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B _
        ring
      _≤dp r*ρ^2:=mul_le_mul_of_nonneg_left
        (XuGap.ActualWickGeneratedBase851.actualExplicitCanonicalOpenWeightedMassJan02
          ρ hρ [.inl r.1,.inr r.2.1]) (hd r)
      _=_:=mul_comm _ _
  · simp only [actualOldSelectedPostRolePrice432,actualOldSelectedPostRoleTotalPrice432]
    calc
      _ = sp r*(∑B:Finset (EndLabel G),ρ^B.card*
        ‖actualOutputCoefficient B (1:GraphExt G)‖):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B _
        ring
      _≤sp r*1:=mul_le_mul_of_nonneg_left
        (by simpa [openProduct] using
          (XuGap.ActualWickGeneratedBase851.actualExplicitCanonicalOpenWeightedMassJan02
            ρ hρ ([]:List (EndLabel G)))) (hs r)
      _=_:=mul_one _

theorem actualExplicitPostBasisWeightedMassJan02
    (ρ:ℝ)(hρ:0≤ρ)(dp:ActualPostGraphKey D.shape→ℝ)
    (sp:ActualClosedScalarKey SLog.shape→ℝ)(z:Chart)
    (hd:∀r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (keys:List (ActualOldSelectedPostRole432 D SLog)):
    (∑B:Finset (EndLabel G),ρ^B.card*
      actualOldSelectedPostBasisPrice432 D SLog 1 dp sp keys B)≤
      (keys.map (actualOldSelectedPostRoleTotalPrice432 D SLog ρ dp sp)).prod:=by
  induction keys with
  | nil=>simpa [actualOldSelectedPostBasisPrice432,openProduct] using
      (XuGap.ActualWickGeneratedBase851.actualExplicitCanonicalOpenWeightedMassJan02
        ρ hρ ([]:List (EndLabel G)))
  | cons k ks ih=>
    simp only [actualOldSelectedPostBasisPrice432,List.map_cons,List.prod_cons]
    have hk:∀B,0≤actualOldSelectedPostRolePrice432 D SLog 1 dp sp k B:=
      fun B=>(norm_nonneg _).trans (actualExplicitPostRolePriceAtJan02 D SLog 1 dp sp z hd hs k B)
    have hks:∀B,0≤actualOldSelectedPostBasisPrice432 D SLog 1 dp sp ks B:=
      fun B=>(norm_nonneg _).trans (actualExplicitPostBasisPriceAtJan02 D SLog 1 dp sp z hd hs ks B)
    have hkm:=actualExplicitPostRoleWeightedMassJan02 D SLog ρ hρ dp sp
      (fun r=>(norm_nonneg _).trans (hd r)) (fun r=>(norm_nonneg _).trans (hs r)) k
    exact (actualOldPositiveExteriorBasisProduct_weightedMass432 ρ hρ _ _ hk hks).trans
      (mul_le_mul hkm ih
        (Finset.sum_nonneg fun B _=>mul_nonneg (pow_nonneg hρ _) (hks B))
        ((Finset.sum_nonneg fun B _=>mul_nonneg (pow_nonneg hρ _) (hk B)).trans hkm))

end
end Step17Source.Occupied.Marked
