import XuGap.ActualU2ActualParticleHoleWick
import XuGap.ActualU2PairedSourceSupport
import XuGap.ActualU2LocalContact
import XuGap.ActualU2FieldColumn
namespace XuGap.ActualU2NativeParticleHole
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation
open ActualU2FieldColumn ActualU2PairedSourceSupport ActualU2ChargeOrientation ActualU2PairPfStandard ActualU2LocalContact
def nativePlus (n:ℕ) (a:Fin (pairCount n)):Bool := decide (pairWeight n a=(-1:ℂ))
theorem native_chir_sign (n:ℕ) (a:Fin (pairCount n)):
    chirSign (nativePlus n a)= -pairWeight n a := by
  unfold nativePlus chirSign pairWeight localPairWeight
  split_ifs <;> norm_num at *
theorem native_contact_basis (n:ℕ) [NeZero n] (i j:PairSlot (pairCount n)) :
    contactB (nativePlus n) (basisVec i) (basisVec j)=
      (orderedMatrix ((charge:Op n)⁻¹)) (originalPairSlot n i) (originalPairSlot n j) := by
  rw [contactB_basis_proj,LinearMap.smul_apply,LinearMap.proj_apply,native_chir_sign,actual_contact_inverse,actual_aux_pair_matrix]
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  unfold pairMatrix partner pairSign
  by_cases h:a=c
  · subst c
    fin_cases b <;> fin_cases d <;> simp [basisVec,Pi.single_apply]
  · simp [h,basisVec,Pi.single_apply,Eq.comm]
theorem local_pair_chir (c:Fin 6) (k:Fin 2) :
    gradingSpin (pairSlot (c,k)).1 (pairSlot (c,k)).1= -localPairWeight c := by
  fin_cases c <;> fin_cases k <;> norm_num [pairSlot,finProdFinEquiv,Equiv.prodAssoc,Equiv.prodComm,gradingSpin,localPairWeight]
theorem native_pair_chir_diagonal (n:ℕ) (i:PairIndex (pairCount n)) :
    (chir:Op n) ((pairToSlot n) i) ((pairToSlot n) i)=chirSign (nativePlus n i.1) := by
  rcases i with ⟨a,k⟩
  obtain ⟨⟨s,c⟩,rfl⟩:=(finProdFinEquiv (m:=Vcount n) (n:=6)).surjective a
  rw [native_chir_sign]
  simp only [chir,liftSpin,pairToSlot,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.symm_apply_apply,Equiv.prodAssoc_apply,pairWeight]
  simpa [Prod.map] using local_pair_chir c k
#print axioms native_chir_sign
#print axioms native_contact_basis
#print axioms local_pair_chir
#print axioms native_pair_chir_diagonal
end
end XuGap.ActualU2NativeParticleHole
