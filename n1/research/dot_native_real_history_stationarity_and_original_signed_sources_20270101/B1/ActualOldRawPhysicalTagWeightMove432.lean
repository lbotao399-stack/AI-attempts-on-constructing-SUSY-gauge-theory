import ActualOldRawSignedSelectedBondMove432
import ActualOldNativePhysicalTagRegistration432

/-! Actual original finite site/failure and J-fold bond
tag weights invariant under the TRUE full tag bijections
and decoder square. In particular fallback is not uniform
on distinct physical connector values. Source-only. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {D B:Type*}[Fintype D][Fintype B]

theorem actualOldBoxPushWeightMove432
    (E:D≃D)(F:B≃B)(decode decode':D→B)
    (h:∀d,decode'(E d)=F(decode d))(b:B):
    actualOldBoxPushWeight432 decode' (F b)=actualOldBoxPushWeight432 decode b:=by
  classical
  unfold actualOldBoxPushWeight432
  rw [←E.sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  simp [h,actualOldUniformReference432,F.injective.eq_iff]

variable {Ω Ω' A:Type*}[Fintype A]
theorem actualOldEligibleWeightMove432
    (E:A≃A)(p:Ω→A→Prop)(p':Ω'→A→Prop)
    [∀u a,Decidable (p u a)][∀u a,Decidable (p' u a)]
    (U:Ω)(U':Ω')(h:∀a,p' U' (E a)↔p U a)(a:A):
    originalEligibleWeight944 p' U' (E a)=originalEligibleWeight944 p U a:=by
  classical
  have he:(Finset.univ.filter (p U)).map E.toEmbedding=Finset.univ.filter (p' U'):=by
    ext k
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h x).mpr hx
    · intro hk
      exact ⟨E.symm k,(h (E.symm k)).mp (by simpa using hk),E.apply_symm_apply k⟩
  have hc:(Finset.univ.filter (p' U')).card=(Finset.univ.filter (p U)).card:=by
    rw [←he,Finset.card_map]
  unfold originalEligibleWeight944
  rw [hc]
  exact if_congr (propext (h a)) rfl rfl

end XuGap

namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G G':RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U U':Config n)(y y':Site m)(e e':Link m)
variable (EA:TagA≃TagA)(EB:TagB≃TagB)(ED:(Fin JN→Box)≃(Fin JN→Box))
variable (hSite:rawSiteOK432 G' U' y'↔rawSiteOK432 G U y)
variable (hEligible:∀a,rawSiteEligible432 G' U' y' (EA a)↔rawSiteEligible432 G U y a)
variable (α α':Site m→TagA)
variable (hBond:rawBondOK432 G' U' α' e'↔rawBondOK432 G U α e)
variable (hDecode:∀d,G'.decode e' (ED d)=EB(G.decode e d))

theorem actualOldRawSiteTagWeightMove432(a:TagA):
    actualOldSiteBranchWeight432 (fun (_:Unit)=>rawSiteOK432 G') (fun (_:Unit)=>rawSiteEligible432 G') () U' y' (EA a)=
    actualOldSiteBranchWeight432 (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G) () U y a:=by
  classical
  unfold actualOldSiteBranchWeight432
  by_cases h:rawSiteOK432 G U y
  · simp [h,hSite.mpr h,actualOldUniformReference432]
  · have h':¬rawSiteOK432 G' U' y':=fun ht=>h(hSite.mp ht)
    simp only [if_neg h,if_neg h']
    exact actualOldEligibleWeightMove432 EA _ _ U U' hEligible a

theorem actualOldRawBondTagWeightMove432(b:TagB):
    actualOldBondBranchWeight432 JN (fun (_:Unit)=>rawBondOK432 G') G'.decode () U' α' e' (EB b)=
    actualOldBondBranchWeight432 JN (fun (_:Unit)=>rawBondOK432 G) G.decode () U α e b:=by
  classical
  unfold actualOldBondBranchWeight432
  by_cases h:rawBondOK432 G U α e
  · simp [h,hBond.mpr h,actualOldUniformReference432]
  · have h':¬rawBondOK432 G' U' α' e':=fun ht=>h(hBond.mp ht)
    simp only [if_neg h,if_neg h']
    exact actualOldBoxPushWeightMove432 ED EB _ _ hDecode b

end
end XuGap.ActualOldReverseRawTaggedPredictor432
