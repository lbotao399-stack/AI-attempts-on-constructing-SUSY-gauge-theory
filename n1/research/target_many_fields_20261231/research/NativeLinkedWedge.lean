import NativePairIndex
import XuGap.ActualU2OccupiedWedgeAnnihilation
import XuGap.ActualU2PairedTopRecursion
set_option linter.unusedSectionVars false
namespace Step17Source.Occupied.NativePair
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open Matrix XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2PhysicalTopFunctional
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2ExteriorCAR
open XuGap.ActualU2OccupiedWedgeAnnihilation XuGap.ActualU2PairedTopRecursion
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
variable (N : ℕ+)
def pairedVec (N:ℕ+):Euc N→ₗ[ℂ]PVec (pairCount N.val) where
  toFun x i:=x (pairToSlot N.val i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def pairedVecInv (v:PVec (pairCount N.val)):Euc N :=
  (WithLp.equiv 2 (Slot N.val→ℂ)).symm (fun i=>v ((pairToSlot N.val).symm i))
theorem pairedVec_inverse (v:PVec (pairCount N.val)):pairedVec N (pairedVecInv N v)=v := by
  funext i
  change v ((pairToSlot N.val).symm (pairToSlot N.val i))=v i
  rw [Equiv.symm_apply_apply]
theorem pairedVec_operator (A:Op N.val) (x:Euc N):
    pairedVec N (Matrix.toEuclideanLin A x)=pairNative A (pairedVec N x) := by
  funext i
  rw [pairNative_apply]
  change (∑ j:Slot N.val,A (pairToSlot N.val i) j*x j)=
    ∑ j:PairSlot (pairCount N.val),A (pairToSlot N.val i) (pairToSlot N.val j)*x (pairToSlot N.val j)
  exact (Fintype.sum_equiv (pairToSlot N.val) _ _ (fun _=>rfl)).symm
theorem pairedVec_dual_inner (x y:Euc N):
    dualOf (pairedVec N (cvec N x)) (pairedVec N y)=⟪x,y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dualOf,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  change (∑ i, cvec N x (pairToSlot N.val i)*y (pairToSlot N.val i))= ∑ i:Slot N.val,y i*star (x i)
  exact Fintype.sum_equiv (pairToSlot N.val) _ _ (fun i=>by rw [cvec_apply,mul_comm])
theorem pairedVec_J (x:Euc N):
    pairJ (pairedVec N x)=pairedVec N (Matrix.toEuclideanLin (J N) x) := by
  rw [pairedVec_operator N,pairNative_J N]
theorem pairJ_dual_partner (x y z:Euc N) (h:y= -antiunitary N x):
    dualOf (pairJ (pairedVec N x)) (pairedVec N z)= -⟪y,z⟫_ℂ := by
  rw [pairedVec_J N]
  have hc:cvec N y= -(Matrix.toEuclideanLin (J N) x) := by
    rw [h,cvec_neg,antiunitary,conjugate_matrix_vector,J_real,cvec_square]
  have hh:pairedVec N (Matrix.toEuclideanLin (J N) x)= -(pairedVec N (cvec N y)) := by rw [hc,map_neg,neg_neg]
  rw [hh,map_neg,LinearMap.neg_apply,pairedVec_dual_inner N]

def pairedColumns (L:List (Euc N×Euc N)):List (PVec (pairCount N.val)×PVec (pairCount N.val)) :=
  L.map (fun z=>(pairedVec N z.1,pairedVec N z.2))
theorem dual_pairwise (L:List (Euc N×Euc N))
    (hpair:∀ v∈L,v.2= -antiunitary N v.1)
    (hcross:L.Pairwise (fun u v=>⟪u.1,v.1⟫_ℂ=0 ∧ ⟪u.1,v.2⟫_ℂ=0 ∧ ⟪u.2,v.1⟫_ℂ=0 ∧ ⟪u.2,v.2⟫_ℂ=0)):
    (pairedColumns N L).Pairwise fun u v=>dualOf (pairJ u.1) v.1=0 ∧ dualOf (pairJ u.1) v.2=0 := by
  induction L with
  | nil => simp [pairedColumns]
  | cons u L ih =>
    have hc:=List.pairwise_cons.mp hcross
    change ((pairedVec N u.1,pairedVec N u.2)::pairedColumns N L).Pairwise _
    rw [List.pairwise_cons]
    refine ⟨?_,ih (fun v hv=>hpair v (List.mem_cons_of_mem _ hv)) hc.2⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
    have hh:=hc.1 v hv
    have hu:=hpair u List.mem_cons_self
    constructor
    · rw [pairJ_dual_partner N u.1 u.2 v.1 hu,hh.2.2.1,neg_zero]
    · rw [pairJ_dual_partner N u.1 u.2 v.2 hu,hh.2.2.2,neg_zero]
theorem native_pair_top_recursion {K:ℕ} (U:Paper.GaugeField (N*2)) (L:List (Euc N×Euc N))
    (hL:GoodPairs (antiunitary N) (occupiedRange N U) L)
    (e:Fin K≃XuGap.ActualU2ReferenceBra.PlusSlot (nativePlus N.val)):
    topFunctional (nativePlus N.val) e (pairWedge (pairedColumns N L))=topFunctional (nativePlus N.val) e 1 := by
  apply paired_top_recursion _ (dualOf.comp pairJ)
  · exact topFunctional_pair_recursion _ _
  · intro z hz
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
    have hh:=hL.1 v hv
    change dualOf (pairJ (pairedVec N v.1)) (pairedVec N v.2)= -1
    rw [pairJ_dual_partner N v.1 v.2 v.2 hh.2.2.1,hh.2.2.2.2.1]
  · exact dual_pairwise N L (fun v hv=>(hL.1 v hv).2.2.1) hL.2.1
theorem occupied_vec_fixed (U:Paper.GaugeField (N*2)) (h:Paper.Regular (Paper.fermionLinks U))
    (z:Euc N) (hz:z∈occupiedRange N U):Matrix.toEuclideanLin (occupiedLinked N U) z=z := by
  obtain ⟨x,rfl⟩:=hz
  ext j
  change (occupiedLinked N U *ᵥ (occupiedLinked N U *ᵥ fun i=>x i)) j=(occupiedLinked N U *ᵥ fun i=>x i) j
  rw [Matrix.mulVec_mulVec]
  exact congrArg (fun A : Op N.val => (A *ᵥ fun i=>x i) j) (occupied_projection N U h).1
theorem pair_native_creation (U:Paper.GaugeField (N*2)) (L:List (Euc N×Euc N))
    (hL:GoodPairs (antiunitary N) (occupiedRange N U) L) (v:PVec (pairCount N.val)):
    creation (pairNative (occupiedLinked N U) v) (pairWedge (pairedColumns N L))=0 := by
  apply occupied_pair_creation_zero
  intro x
  rw [←pairedVec_inverse N x,←pairedVec_operator N]
  have hx:Matrix.toEuclideanLin (occupiedLinked N U) (pairedVecInv N x)∈occupiedRange N U:=⟨_,rfl⟩
  rw [←hL.2.2] at hx
  have hh (z:Euc N) (hz:z∈Submodule.span ℂ {u:Euc N|u∈pairFlat L}) :
      pairedVec N z∈Submodule.span ℂ {u:PVec (pairCount N.val)|u∈flatPairs (pairedColumns N L)} := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      apply Submodule.subset_span
      obtain ⟨w,hw,hm⟩:=List.mem_flatMap.mp hz
      have hw':(pairedVec N w.1,pairedVec N w.2)∈pairedColumns N L:=List.mem_map.mpr ⟨w,hw,rfl⟩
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
theorem pair_native_dual_zero (U:Paper.GaugeField (N*2)) (h:Paper.Regular (Paper.fermionLinks U))
    (x:PVec (pairCount N.val)) (z:Euc N) (hz:z∈occupiedRange N U):
    dualOf (pairNative ((1-occupiedLinked N U).map star) x) (pairedVec N z)=0 := by
  rw [←pairedVec_inverse N x,←pairedVec_operator N]
  have hc:=conjugate_matrix_vector N (1-occupiedLinked N U) (cvec N (pairedVecInv N x))
  rw [cvec_square] at hc
  rw [←hc,pairedVec_dual_inner N]
  have hs:(1-occupiedLinked N U:Op N.val).conjTranspose=1-occupiedLinked N U := by
    change star (1-occupiedLinked N U:Op N.val)=_
    rw [star_sub,star_one,(occupied_projection N U h).2]
  have hq:Matrix.toEuclideanLin (1-occupiedLinked N U) z=0 := by
    ext j
    change ((1-occupiedLinked N U)*ᵥ fun i=>z i) j=0
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    have hp:=congrArg (fun x:Euc N=>x j) (occupied_vec_fixed N U h z hz)
    change (occupiedLinked N U *ᵥ fun i=>z i) j=z j at hp
    change z j-(occupiedLinked N U *ᵥ fun i=>z i) j=0
    rw [hp,sub_self]
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hs,hq,inner_zero_right]
theorem pair_native_annihilation (U:Paper.GaugeField (N*2)) (h:Paper.Regular (Paper.fermionLinks U))
    (L:List (Euc N×Euc N)) (hL:GoodPairs (antiunitary N) (occupiedRange N U) L)
    (v:PVec (pairCount N.val)):
    annihilation (dualOf (pairNative ((1-occupiedLinked N U).map star) v)) (pairWedge (pairedColumns N L))=0 := by
  apply occupied_pair_annihilation_zero (pairedColumns N L) (dualOf.comp (pairNative ((1-occupiedLinked N U).map star)))
  intro x z hz
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
  exact ⟨pair_native_dual_zero N U h x w.1 (hL.1 w hw).1,pair_native_dual_zero N U h x w.2 (hL.1 w hw).2.1⟩

end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.native_pair_top_recursion
#print axioms Step17Source.Occupied.NativePair.pair_native_creation
#print axioms Step17Source.Occupied.NativePair.pair_native_annihilation
