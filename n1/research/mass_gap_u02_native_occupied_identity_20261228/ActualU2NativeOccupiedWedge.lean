import XuGap.ActualU2NativeQuaternionicBasis
import XuGap.ActualU2NativeOccupiedTransport
import XuGap.ActualU2OccupiedWedgeAnnihilation
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2NativeOccupiedWedge
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2JDet ActualU2ChargeOrientation
open ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2NativeParticleHole ActualU2OccupiedWardOperators
open ActualU2NativeOccupiedTransport ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis
open ActualU2SectorProjection ActualU2OccupiedWardMatrix ActualU2GWAlgebra
open ActualU2ExteriorCAR ActualU2OccupiedWedgeAnnihilation ActualU2PairedTopRecursion
variable {n:ℕ} [NeZero n]
def pairedVec (n:ℕ):Euc n→ₗ[ℂ]PVec (pairCount n) where
  toFun x i:=x (pairToSlot n i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def pairedVecInv (v:PVec (pairCount n)):Euc n :=
  (WithLp.equiv 2 (Slot n→ℂ)).symm (fun i=>v ((pairToSlot n).symm i))
theorem pairedVec_inverse (v:PVec (pairCount n)):pairedVec n (pairedVecInv v)=v := by
  funext i
  change v ((pairToSlot n).symm (pairToSlot n i))=v i
  rw [Equiv.symm_apply_apply]
theorem pairedVec_operator (A:Op n) (x:Euc n):
    pairedVec n (Matrix.toEuclideanLin A x)=pairNative A (pairedVec n x) := by
  funext i
  rw [pairNative_apply]
  change (∑ j:Slot n,A (pairToSlot n i) j*x j)=
    ∑ j:PairSlot (pairCount n),A (pairToSlot n i) (pairToSlot n j)*x (pairToSlot n j)
  exact (Fintype.sum_equiv (pairToSlot n) _ _ (fun _=>rfl)).symm
theorem pairedVec_dual_inner (x y:Euc n):
    dualOf (pairedVec n (cvec x)) (pairedVec n y)=⟪x,y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dualOf,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  change (∑ i, cvec x (pairToSlot n i)*y (pairToSlot n i))= ∑ i:Slot n,y i*star (x i)
  exact Fintype.sum_equiv (pairToSlot n) _ _ (fun i=>by rw [cvec_apply,mul_comm])
theorem pairedVec_J (x:Euc n):
    pairJ (pairedVec n x)=pairedVec n (Matrix.toEuclideanLin (J:Op n) x) := by
  rw [pairedVec_operator,pairNative_J]
theorem pairJ_dual_partner (x y z:Euc n) (h:y= -nativeAntiunitary x):
    dualOf (pairJ (pairedVec n x)) (pairedVec n z)= -⟪y,z⟫_ℂ := by
  rw [pairedVec_J]
  have hc:cvec y= -(Matrix.toEuclideanLin (J:Op n) x) := by
    rw [h,cvec_neg,nativeAntiunitary,conjugate_matrix_vector,J_real,cvec_square]
  have hh:pairedVec n (Matrix.toEuclideanLin (J:Op n) x)= -(pairedVec n (cvec y)) := by rw [hc,map_neg,neg_neg]
  rw [hh,map_neg,LinearMap.neg_apply,pairedVec_dual_inner]

def pairedColumns (L:List (Euc n×Euc n)):List (PVec (pairCount n)×PVec (pairCount n)) :=
  L.map (fun z=>(pairedVec n z.1,pairedVec n z.2))
theorem dual_pairwise (L:List (Euc n×Euc n))
    (hpair:∀ v∈L,v.2= -nativeAntiunitary v.1)
    (hcross:L.Pairwise (fun u v=>⟪u.1,v.1⟫_ℂ=0 ∧ ⟪u.1,v.2⟫_ℂ=0 ∧ ⟪u.2,v.1⟫_ℂ=0 ∧ ⟪u.2,v.2⟫_ℂ=0)):
    (pairedColumns L).Pairwise fun u v=>dualOf (pairJ u.1) v.1=0 ∧ dualOf (pairJ u.1) v.2=0 := by
  induction L with
  | nil => simp [pairedColumns]
  | cons u L ih =>
    have hc:=List.pairwise_cons.mp hcross
    change ((pairedVec n u.1,pairedVec n u.2)::pairedColumns L).Pairwise _
    rw [List.pairwise_cons]
    refine ⟨?_,ih (fun v hv=>hpair v (List.mem_cons_of_mem _ hv)) hc.2⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
    have hh:=hc.1 v hv
    have hu:=hpair u List.mem_cons_self
    constructor
    · rw [pairJ_dual_partner u.1 u.2 v.1 hu,hh.2.2.1,neg_zero]
    · rw [pairJ_dual_partner u.1 u.2 v.2 hu,hh.2.2.2,neg_zero]
theorem native_pair_top_recursion {K:ℕ} (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    (e:Fin K≃ActualU2ReferenceBra.PlusSlot (nativePlus n)):
    topFunctional (nativePlus n) e (pairWedge (pairedColumns L))=topFunctional (nativePlus n) e 1 := by
  apply paired_top_recursion _ (dualOf.comp pairJ)
  · exact topFunctional_pair_recursion _ _
  · intro z hz
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
    have hh:=hL.1 v hv
    change dualOf (pairJ (pairedVec n v.1)) (pairedVec n v.2)= -1
    rw [pairJ_dual_partner v.1 v.2 v.2 hh.2.2.1,hh.2.2.2.2.1]
  · exact dual_pairwise L (fun v hv=>(hL.1 v hv).2.2.1) hL.2.1
theorem occupied_vec_fixed (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (z:Euc n) (hz:z∈occupiedRange U):Matrix.toEuclideanLin (occupied U) z=z := by
  obtain ⟨x,rfl⟩:=hz
  ext j
  change (occupied U *ᵥ (occupied U *ᵥ fun i=>x i)) j=(occupied U *ᵥ fun i=>x i) j
  rw [Matrix.mulVec_mulVec,occupied_projector β U h]
theorem pair_native_creation (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L) (v:PVec (pairCount n)):
    creation (pairNative (occupied U) v) (pairWedge (pairedColumns L))=0 := by
  apply occupied_pair_creation_zero
  intro x
  rw [←pairedVec_inverse x,←pairedVec_operator]
  have hx:Matrix.toEuclideanLin (occupied U) (pairedVecInv x)∈occupiedRange U:=⟨_,rfl⟩
  rw [←hL.2.2] at hx
  have hh (z:Euc n) (hz:z∈Submodule.span ℂ {u:Euc n|u∈pairFlat L}) :
      pairedVec n z∈Submodule.span ℂ {u:PVec (pairCount n)|u∈flatPairs (pairedColumns L)} := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      apply Submodule.subset_span
      obtain ⟨w,hw,hm⟩:=List.mem_flatMap.mp hz
      have hw':(pairedVec n w.1,pairedVec n w.2)∈pairedColumns L:=List.mem_map.mpr ⟨w,hw,rfl⟩
      rcases List.mem_cons.mp hm with h|h
      · subst z
        exact List.mem_flatMap.mpr ⟨_,hw',by simp⟩
      · have h':z=w.2:=by simpa using h
        subst z
        exact List.mem_flatMap.mpr ⟨_,hw',by simp⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul t u _ hu => rw [map_smul]; exact Submodule.smul_mem _ t hu
  exact hh _ hx
theorem pair_native_dual_zero (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (x:PVec (pairCount n)) (z:Euc n) (hz:z∈occupiedRange U):
    dualOf (pairNative ((1-occupied U).map star) x) (pairedVec n z)=0 := by
  rw [←pairedVec_inverse x,←pairedVec_operator]
  have hc:=conjugate_matrix_vector (1-occupied U) (cvec (pairedVecInv x))
  rw [cvec_square] at hc
  rw [←hc,pairedVec_dual_inner]
  have hs:(1-occupied U:Op n).conjTranspose=1-occupied U := by
    change star (1-occupied U:Op n)=_
    rw [star_sub,star_one,occupied_selfadjoint β U h]
  have hq:Matrix.toEuclideanLin (1-occupied U) z=0 := by
    ext j
    change ((1-occupied U)*ᵥ fun i=>z i) j=0
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    have hp:=congrArg (fun x:Euc n=>x j) (occupied_vec_fixed β U h z hz)
    change (occupied U *ᵥ fun i=>z i) j=z j at hp
    change z j-(occupied U *ᵥ fun i=>z i) j=0
    rw [hp,sub_self]
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hs,hq,inner_zero_right]
theorem pair_native_annihilation (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (L:List (Euc n×Euc n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    (v:PVec (pairCount n)):
    annihilation (dualOf (pairNative ((1-occupied U).map star) v)) (pairWedge (pairedColumns L))=0 := by
  apply occupied_pair_annihilation_zero (pairedColumns L) (dualOf.comp (pairNative ((1-occupied U).map star)))
  intro x z hz
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
  exact ⟨pair_native_dual_zero β U h x w.1 (hL.1 w hw).1,pair_native_dual_zero β U h x w.2 (hL.1 w hw).2.1⟩
#print axioms occupied_vec_fixed
#print axioms pair_native_creation
#print axioms pair_native_dual_zero
#print axioms pair_native_annihilation
#print axioms dual_pairwise
#print axioms native_pair_top_recursion
#print axioms pairedVec_inverse
#print axioms pairedVec_operator
#print axioms pairedVec_dual_inner
#print axioms pairedVec_J
#print axioms pairJ_dual_partner
end
end XuGap.ActualU2NativeOccupiedWedge
