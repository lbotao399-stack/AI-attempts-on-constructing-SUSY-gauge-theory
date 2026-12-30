import ActualPairScalar

/-! Ordinary common quaternionic pairing is unchanged by the complete
actual eigenframe, with the precise minus sign on its first partner.
This identifies the physical quadratic pairing form, not just the
energy spectrum. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.Heat
open Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 (Op Slot)
variable {N : ℕ+} {U : Paper.GaugeField (N*2)}
variable (h:Paper.Regular (Paper.fermionLinks U))

def frameMate (i:Slot N.val) : Slot N.val :=
  let j := (pairedSlotEquiv h).symm i
  pairedSlotEquiv h (j.1,1-j.2)

def frameSign (i:Slot N.val) : ℂ :=
  if ((pairedSlotEquiv h).symm i).2=0 then -1 else 1

def framePairing : Op N.val :=
  fun i j=>if i=frameMate h j then frameSign h j else 0

theorem pairVec_partner_reverse (j:ActualPair h) :
    antiunitary N (pairVec h (j,1))=pairVec h (j,0) := by
  rw [pairVec_partner,antiunitary_neg,antiunitary_square,neg_neg]

theorem frame_pairing_column (i:Slot N.val) :
    J N *ᵥ (fun j=>star ((frameU h).val j i)) =
      frameSign h i • (fun j=>(frameU h).val j (frameMate h i)) := by
  let p := (pairedSlotEquiv h).symm i
  have hp : pairedSlotEquiv h p=i := (pairedSlotEquiv h).apply_symm_apply i
  rw [←hp]
  unfold frameSign frameMate
  simp only [Equiv.symm_apply_apply,frameU_apply]
  rcases p with ⟨j,b⟩
  have hb : b=0 ∨ b=1 := by omega
  rcases hb with hb|hb
  · subst b
    simp only [if_true,sub_zero,neg_one_smul]
    have hh := pairVec_partner h j
    have he : antiunitary N (pairVec h (j,0))= -(pairVec h (j,1)) := by rw [hh,neg_neg]
    funext k
    change (antiunitary N (pairVec h (j,0))) k = -(pairVec h (j,1) k)
    exact congrArg (fun x:Euc N=>x k) he
  · subst b
    simp only [if_neg (by decide : (1:Fin 2)≠0),sub_self,one_smul]
    have hh:=pairVec_partner_reverse h j
    funext k
    change (antiunitary N (pairVec h (j,1))) k = pairVec h (j,0) k
    exact congrArg (fun x:Euc N=>x k) hh

theorem frame_pairing_intertwines :
    J N * (frameU h).val.map star=(frameU h).val*framePairing h := by
  ext i j
  have hh:=congrFun (frame_pairing_column h j) i
  rw [Matrix.mul_apply]
  change ∑ k,J N i k*star ((frameU h).val k j)=_
  rw [show (∑ k,J N i k*star ((frameU h).val k j))=
      (J N *ᵥ (fun k=>star ((frameU h).val k j))) i by rfl,frame_pairing_column]
  rw [Matrix.mul_apply,Finset.sum_eq_single (frameMate h j)]
  · simp [framePairing,mul_comm]
  · intro k _ hk
    simp [framePairing,hk]
  · simp

/-- The same physical skew pairing J has the exact oriented frame
matrix, retaining both blocks and the pair partner sign. -/
theorem physical_pairing_invariant :
    (frameU h).val*framePairing h*(frameU h).valᵀ = J N := by
  rw [←frame_pairing_intertwines,mul_assoc]
  have hu : (frameU h).val.map star * (frameU h).valᵀ = 1 := by
    have hh : (frameU h).val * star ((frameU h).val) = 1 := (frameU h).property.2
    have hp := congrArg (fun A:Op N.val=>A.map star) hh
    rw [show ∀ A B:Op N.val,(A*B).map star=A.map star*B.map star from
        fun A B=>(starRingEnd ℂ).mapMatrix.map_mul A B,
      show (star ((frameU h).val)).map star=(frameU h).valᵀ by ext i j; simp [Matrix.star_apply],
      show (1:Op N.val).map star=1 from (starRingEnd ℂ).mapMatrix.map_one] at hp
    exact hp
  rw [hu,mul_one]

#print axioms pairVec_partner_reverse
#print axioms frame_pairing_intertwines
#print axioms physical_pairing_invariant
end Step18Aux.Heat
