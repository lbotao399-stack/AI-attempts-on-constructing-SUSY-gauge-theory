import XuGap.ActualU2NativeOccupiedWedge
import XuGap.ActualU2QuaternionicRowDilation
import XuGap.ActualU2GramPfWedgeExpansion
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2NativeOccupationMatrix
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2PairParticleHole
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicRowDilation ActualU2GramPfWedgeExpansion
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge ActualU2NativeOccupiedTransport
open ActualU2PhysicalTopFunctional
variable {n:ℕ} [NeZero n]
def nativeOccupiedMatrix (L:List (Euc n×Euc n)):QRows (pairCount n) L.length :=
  fun i j=>if j.2=0 then pairedVec n (L.get j.1).1 i else pairedVec n (L.get j.1).2 i
theorem native_matrix_column_zero (L:List (Euc n×Euc n)) (a:Fin L.length):
    (fun i=>nativeOccupiedMatrix L i (a,0))=pairedVec n (L.get a).1 := by funext i; simp [nativeOccupiedMatrix]
theorem native_matrix_column_one (L:List (Euc n×Euc n)) (a:Fin L.length):
    (fun i=>nativeOccupiedMatrix L i (a,1))=pairedVec n (L.get a).2 := by funext i; simp [nativeOccupiedMatrix]
theorem Jstd_vector_pairJ (v:PVec (pairCount n)):Jstd (pairCount n)*ᵥ v=pairJ v := by
  funext i
  rw [←pairNative_J,pairNative_apply]
  simp [native_pairJ_entry,Matrix.mulVec,dotProduct,Jstd]
theorem native_paired_columns_relation (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L):
    nativeOccupiedMatrix L*Jstd L.length=Jstd (pairCount n)*(nativeOccupiedMatrix L).map star := by
  ext i j
  rcases j with ⟨a,b⟩
  let u:=(L.get a).1
  let v:=(L.get a).2
  have hv:v= -nativeAntiunitary u:=(hL.1 _ (List.get_mem _ _)).2.2.1
  have hu:u=nativeAntiunitary v := by
    rw [hv,native_antiunitary_neg,native_antiunitary_square,neg_neg]
  have h0:pairJ (fun k=>star (nativeOccupiedMatrix L k (a,0)))= -(pairedVec n v) := by
    rw [show (fun k=>star (nativeOccupiedMatrix L k (a,0)))=pairedVec n (cvec u) from by funext k; simp [nativeOccupiedMatrix,pairedVec,cvec_apply,u,v]]
    rw [pairedVec_J,←nativeAntiunitary,hv,map_neg,neg_neg]
  have h1:pairJ (fun k=>star (nativeOccupiedMatrix L k (a,1)))=pairedVec n u := by
    rw [show (fun k=>star (nativeOccupiedMatrix L k (a,1)))=pairedVec n (cvec v) from by funext k; simp [nativeOccupiedMatrix,pairedVec,cvec_apply,u,v]]
    rw [pairedVec_J,←nativeAntiunitary,←hu]
  fin_cases b
  · have hh:=congrArg (fun z:PVec (pairCount n)=>z i) h0
    rw [←Jstd_vector_pairJ] at hh
    have hleft:(nativeOccupiedMatrix L*Jstd L.length) i (a,0)= -(pairedVec n v i) := by
      simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Jstd,pairMatrix,nativeOccupiedMatrix,v]
    change (nativeOccupiedMatrix L*Jstd L.length) i (a,0)=(Jstd (pairCount n)*((nativeOccupiedMatrix L).map star)) i (a,0)
    rw [hleft]
    exact hh.symm
  · have hh:=congrArg (fun z:PVec (pairCount n)=>z i) h1
    rw [←Jstd_vector_pairJ] at hh
    have hleft:(nativeOccupiedMatrix L*Jstd L.length) i (a,1)=pairedVec n u i := by
      simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Jstd,pairMatrix,nativeOccupiedMatrix,u]
    change (nativeOccupiedMatrix L*Jstd L.length) i (a,1)=(Jstd (pairCount n)*((nativeOccupiedMatrix L).map star)) i (a,1)
    rw [hleft]
    exact hh.symm
theorem native_occupied_matrix_quaternionic (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L):
    qRect (nativeOccupiedMatrix L)=nativeOccupiedMatrix L := by
  unfold qRect
  rw [←native_paired_columns_relation U L hL,Matrix.mul_assoc,Jstd_unitary_right,Matrix.mul_one]
def nativeColumnVec (L:List (Euc n×Euc n)) (j:PairIndex L.length):Euc n :=
  if j.2=0 then (L.get j.1).1 else (L.get j.1).2
theorem nativeColumn_inner (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L) (i j:PairIndex L.length):
    ⟪nativeColumnVec L i,nativeColumnVec L j⟫_ℂ=if i=j then 1 else 0 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  by_cases he:a=c
  · subst c
    have hh:=hL.1 (L.get a) (List.get_mem _ _)
    have hz:=inner_eq_zero_symm.mp hh.2.2.2.2.2
    have h10:(1:Fin 2)≠0:=by decide
    have h01:(0:Fin 2)≠1:=by decide
    fin_cases b <;> fin_cases d
    · change ⟪nativeColumnVec L (a,0),nativeColumnVec L (a,0)⟫_ℂ=if (a,(0:Fin 2))=(a,0) then 1 else 0
      simp only [nativeColumnVec,if_pos rfl]
      exact hh.2.2.2.1
    · change ⟪nativeColumnVec L (a,0),nativeColumnVec L (a,1)⟫_ℂ=if (a,(0:Fin 2))=(a,1) then 1 else 0
      simp only [nativeColumnVec,if_pos rfl,if_neg h10,Prod.mk.injEq,true_and,h01,if_false]
      exact hh.2.2.2.2.2
    · change ⟪nativeColumnVec L (a,1),nativeColumnVec L (a,0)⟫_ℂ=if (a,(1:Fin 2))=(a,0) then 1 else 0
      simp only [nativeColumnVec,if_pos rfl,if_neg h10,Prod.mk.injEq,true_and,h10,if_false]
      exact hz
    · change ⟪nativeColumnVec L (a,1),nativeColumnVec L (a,1)⟫_ℂ=if (a,(1:Fin 2))=(a,1) then 1 else 0
      simp only [nativeColumnVec,if_pos rfl,if_neg h10]
      exact hh.2.2.2.2.1
  · have hcmp:a<c ∨ c<a:=lt_or_gt_of_ne he
    have hneq (b d:Fin 2):(a,b)≠(c,d):=fun h=>he (congrArg Prod.fst h)
    rw [if_neg (hneq b d)]
    rcases hcmp with hlt|hgt
    · have hh:=List.pairwise_iff_get.mp hL.2.1 a c hlt
      fin_cases b <;> fin_cases d
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2.1
      · exact hh.2.2.2
    · have hh:=List.pairwise_iff_get.mp hL.2.1 c a hgt
      fin_cases b <;> fin_cases d
      · exact inner_eq_zero_symm.mp hh.1
      · exact inner_eq_zero_symm.mp hh.2.2.1
      · exact inner_eq_zero_symm.mp hh.2.1
      · exact inner_eq_zero_symm.mp hh.2.2.2
theorem native_occupation_isometry (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L):
    (nativeOccupiedMatrix L)ᴴ*nativeOccupiedMatrix L=1 := by
  ext i j
  have hh:=nativeColumn_inner U L hL i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
  change (∑ k:Slot n,nativeColumnVec L j k*star (nativeColumnVec L i k))=if i=j then 1 else 0 at hh
  rw [Matrix.mul_apply,Matrix.one_apply]
  have he : (∑ k:PairIndex (pairCount n),star (nativeOccupiedMatrix L k i)*nativeOccupiedMatrix L k j)=
      ∑ k:Slot n,nativeColumnVec L j k*star (nativeColumnVec L i k) := by
    apply Fintype.sum_equiv (pairToSlot n)
    intro k
    change star (nativeOccupiedMatrix L k i)*nativeOccupiedMatrix L k j=
      nativeColumnVec L j (pairToSlot n k)*star (nativeColumnVec L i (pairToSlot n k))
    have h1 (j:PairIndex L.length):nativeOccupiedMatrix L k j=nativeColumnVec L j (pairToSlot n k) := by
      unfold nativeOccupiedMatrix nativeColumnVec
      split_ifs <;> rfl
    rw [h1,h1,mul_comm]
  change (∑ k,star (nativeOccupiedMatrix L k i)*nativeOccupiedMatrix L k j)=_
  rw [he,hh]
#print axioms nativeColumn_inner
#print axioms native_occupation_isometry
#print axioms native_matrix_column_zero
#print axioms native_matrix_column_one
#print axioms Jstd_vector_pairJ
#print axioms native_paired_columns_relation
#print axioms native_occupied_matrix_quaternionic
end
end XuGap.ActualU2NativeOccupationMatrix
