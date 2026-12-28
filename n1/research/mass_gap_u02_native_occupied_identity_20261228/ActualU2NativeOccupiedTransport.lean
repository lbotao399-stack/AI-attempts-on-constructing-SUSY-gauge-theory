import XuGap.ActualU2NativeParticleHole
import XuGap.ActualU2OccupiedWardOperators
import XuGap.ActualU2OccupiedWardMatrix
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000
namespace XuGap.ActualU2NativeOccupiedTransport
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2JDet ActualU2ChargeOrientation
open ActualU2PairPfStandard ActualU2FieldExteriorRepresentation
open ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2NativeParticleHole ActualU2OccupiedWardOperators
open ActualU2SectorProjection ActualU2OccupiedWardMatrix ActualU2GWAlgebra
variable {n:ℕ} [NeZero n]
def pairNative (A:Op n):PVec (pairCount n)→ₗ[ℂ]PVec (pairCount n) :=
  Matrix.mulVecLin (Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm A)
theorem pairNative_apply (A:Op n) (v:PVec (pairCount n)) (i:PairSlot (pairCount n)):
    pairNative A v i = ∑ j,A (pairToSlot n i) (pairToSlot n j)*v j := rfl
theorem pairNative_one : pairNative (1:Op n)=LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  rw [pairNative_apply]
  simp [Matrix.one_apply] 
theorem pairNative_sub (A B:Op n):pairNative (A-B)=pairNative A-pairNative B := by
  apply LinearMap.ext
  intro v
  funext i
  simp [pairNative_apply,sub_mul,Finset.sum_sub_distrib]
theorem pairNative_neg (A:Op n):pairNative (-A)= -pairNative A := by
  apply LinearMap.ext
  intro v
  funext i
  simp [pairNative_apply]
theorem pairNative_mul (A B:Op n):pairNative (A*B)=(pairNative A).comp (pairNative B) := by
  apply LinearMap.ext
  intro v
  change (Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm (A*B)) *ᵥ v =
    (Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm A) *ᵥ ((Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm B) *ᵥ v)
  rw [Matrix.mulVec_mulVec]
  change ((A*B).submatrix (pairToSlot n) (pairToSlot n)) *ᵥ v=
    (A.submatrix (pairToSlot n) (pairToSlot n)*B.submatrix (pairToSlot n) (pairToSlot n))*ᵥ v
  rw [Matrix.submatrix_mul A B (pairToSlot n) (pairToSlot n) (pairToSlot n) (pairToSlot n).bijective]
theorem localJ_entry (c d:Fin 6) (k l:Fin 2):
    (if (pairSlot (c,k)).2=(pairSlot (d,l)).2 then spinJ (pairSlot (c,k)).1 (pairSlot (d,l)).1 else 0)=
      pairMatrix (fun _ : Fin 6 => (1:ℂ)) (c,k) (d,l) := by
  fin_cases c <;> fin_cases d <;> fin_cases k <;> fin_cases l <;>
    norm_num [pairSlot,finProdFinEquiv,Equiv.prodAssoc,Equiv.prodComm,pairMatrix,spinJ] <;> (first | rfl | decide)
theorem native_pairJ_entry (i j:PairSlot (pairCount n)):
    (J:Op n) (pairToSlot n i) (pairToSlot n j)=pairMatrix (fun _=>1) i j := by
  rcases i with ⟨a,k⟩
  rcases j with ⟨b,l⟩
  obtain ⟨⟨s,c⟩,rfl⟩:=(finProdFinEquiv (m:=Vcount n) (n:=6)).surjective a
  obtain ⟨⟨t,d⟩,rfl⟩:=(finProdFinEquiv (m:=Vcount n) (n:=6)).surjective b
  by_cases h:s=t
  · subst t
    simp only [J,liftSpin,pairToSlot,Equiv.trans_apply,Equiv.prodCongr_apply,
      Equiv.symm_apply_apply,Equiv.prodAssoc_apply,Prod.map]
    simpa [pairMatrix] using localJ_entry c d k l
  · have hst:(siteOrder n).symm s≠(siteOrder n).symm t:=fun e=>h ((siteOrder n).symm.injective e)
    have hab:finProdFinEquiv (s,c)≠finProdFinEquiv (t,d):=fun e=>h (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp [J,liftSpin,pairToSlot,Prod.map,hst,pairMatrix,hab]
theorem pairNative_J : pairNative (J:Op n)=pairJ := by
  apply LinearMap.ext
  intro v
  funext i
  rw [pairNative_apply]
  simp only [native_pairJ_entry]
  change (∑ j, pairMatrix (fun _ : Fin (pairCount n)=>1) i j*v j)=pairSign i.2*v (partner i)
  rcases i with ⟨a,b⟩
  fin_cases b <;>
    simp [pairMatrix,partner,pairSign,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem chir_offdiag (i j:Slot n) (h:i≠j):(chir:Op n) i j=0 := by
  rcases i with ⟨x,a,b⟩
  rcases j with ⟨y,c,d⟩
  by_cases hx:x=y <;> by_cases hb:b=d
  · subst y; subst d
    have hne:a≠c:=fun he=>h (by subst c; rfl)
    fin_cases a <;> fin_cases c <;> simp [chir,liftSpin,gradingSpin] at *
  · simp [chir,liftSpin,hb]
  · simp [chir,liftSpin,hx]
  · simp [chir,liftSpin,hx]
theorem pairNative_plus : pairNative (chirPlus:Op n)=plusProjection (nativePlus n) := by
  apply LinearMap.ext
  intro v
  funext i
  rw [pairNative_apply]
  rw [Finset.sum_eq_single i]
  · unfold chirPlus
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq]
    rw [native_pair_chir_diagonal]
    change ((1/2:ℂ) • (1+chirSign (nativePlus n i.1)))*v i=(if nativePlus n i.1 then v i else 0)
    by_cases h:nativePlus n i.1=true <;> simp [chirSign,h] <;> ring
  · intro j _ hij
    have hh:(pairToSlot n i)≠(pairToSlot n j):=fun he=>hij.symm ((pairToSlot n).injective he)
    simp [chirPlus,Matrix.one_apply,hh,chir_offdiag _ _ hh]
  · simp
theorem pairNative_minus : pairNative (chirMinus:Op n)=minusProjection (nativePlus n) := by
  rw [chirMinus_eq_compl,pairNative_sub,pairNative_one,pairNative_plus]
  rfl
#print axioms pairNative_apply
#print axioms pairNative_one
#print axioms pairNative_sub
#print axioms pairNative_neg
#print axioms pairNative_mul
#print axioms localJ_entry
#print axioms native_pairJ_entry
#print axioms pairNative_J
#print axioms chir_offdiag
#print axioms pairNative_plus
#print axioms pairNative_minus
end
end XuGap.ActualU2NativeOccupiedTransport
