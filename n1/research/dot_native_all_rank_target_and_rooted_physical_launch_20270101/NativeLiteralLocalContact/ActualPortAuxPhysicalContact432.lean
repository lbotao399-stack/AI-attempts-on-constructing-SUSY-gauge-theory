import ActualPortAuxContactNativeCore432
import ActualPortMarkedWholeWord432

/-! Exact literal target-light local sigma and corrected lambda fields
in the actual native Grassmann algebra. The sole input is the precise
original auxiliary Gaussian integration-by-parts equation; the
contact −6 is computed from the actual charge, grading and 3 colors. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}
abbrev AuxTx432 (N:Side) := Tx N (Fin 3)
abbrev AuxG432 (N:Side) := actualPortGrass432 (AuxTx432 N⊕AuxTx432 N)
variable [LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

def actualPortAuxPhysicalCharge432 (N:Side):Op (AuxTx432 N) :=
  spin N (Fin 3) actualPortTargetChargeLight432

theorem actualPortAuxTargetSkew432:
    actualPortTargetChargeLight432ᵀ= -actualPortTargetChargeLight432 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [actualPortTargetChargeLight432]

theorem actualPortAuxTargetSquare432:
    actualPortTargetChargeLight432*actualPortTargetChargeLight432= -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [actualPortTargetChargeLight432,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

theorem actualPortAuxPhysicalSquare432 (N:Side):
    actualPortAuxPhysicalCharge432 N*actualPortAuxPhysicalCharge432 N= -1 := by
  unfold actualPortAuxPhysicalCharge432
  rw [spin_mul,actualPortAuxTargetSquare432,spin_neg,spin_one]

theorem actualPortAuxPhysicalSkew432 (N:Side):
    (actualPortAuxPhysicalCharge432 N)ᵀ= -actualPortAuxPhysicalCharge432 N := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h:x=y
  · subst y
    have hs:=congrFun (congrFun actualPortAuxTargetSkew432 s) t
    change actualPortTargetChargeLight432 t s= -actualPortTargetChargeLight432 s t at hs
    by_cases hab:a=b
    · subst b; simp [actualPortAuxPhysicalCharge432,spin,jump_apply,hs]
    · simp [actualPortAuxPhysicalCharge432,spin,jump_apply,hab,Ne.symm hab]
  · simp [actualPortAuxPhysicalCharge432,spin,jump_apply,Matrix.kronecker_apply,h,Ne.symm h]

def actualPortAuxAvoidSite432 (x:Site N)(l:List (AuxTx432 N⊕AuxTx432 N)):Prop :=
  ∀ k:AuxTx432 N,k.1=x→Sum.inl k∉l

theorem actualPortAuxPhysicalRow432 (x:Site N)(l r:List (AuxTx432 N⊕AuxTx432 N))
    (h:actualPortAuxAvoidSite432 x (l++r))(p:AuxTx432 N)(hp:p.1=x):
    ∀ k,actualPortAuxPhysicalCharge432 N p k≠0→Sum.inl k∉l++r := by
  intro k hk
  apply h k
  by_contra hn
  have hh:p.1≠k.1:=fun e=>hn (e.symm.trans hp)
  exact hk (by simp [actualPortAuxPhysicalCharge432,spin,jump_apply,hh])

theorem actualPortAuxPhysicalContactSix432 (u:Bool):
    ∑ s:SpinIdx,∑ t:SpinIdx,∑ _a:Fin 3, actualPortBilinearSpin432 u s t*actualPortTargetChargeLight432 t s= -6 := by
  have ee : ∀ α β : SpinIdx,actualPortBilinearSpin432 u α β=
      !![0,(if u then 1 else 0:ℂ),0,0;
        (if u then -1 else 0:ℂ),0,0,0;
        0,0,0,(if u then 0 else -1:ℂ);
        0,0,(if u then 0 else 1:ℂ),0] α β := by
    intro α β
    fin_cases α <;> fin_cases β <;> cases u <;>
      simp [actualPortBilinearSpin432,actualPortTargetChargeLight432,grading,
        Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num
  simp only [ee]
  cases u <;> simp [Fin.sum_univ_four,actualPortTargetChargeLight432] <;> norm_num

def actualPortAuxRawBilinear432 (x:Site N)(u:Bool):AuxG432 N :=
  ∑ s:SpinIdx,∑ t:SpinIdx,∑ a:Fin 3,actualPortBilinearSpin432 u s t •
    (actualPortAuxSigmaNativeCore432 (x,s,a)*actualPortAuxSigmaNativeCore432 (x,t,a))

def actualPortAuxCorrectedBilinear432 (x:Site N)(u:Bool):AuxG432 N :=
  (∑ s:SpinIdx,∑ t:SpinIdx,∑ a:Fin 3,actualPortBilinearSpin432 u s t •
    (actualPortGrassGen432 (Sum.inr (x,s,a))*actualPortGrassGen432 (Sum.inr (x,t,a))))-6 • 1

theorem actualPortAuxPhysicalBilinear432 (B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (x:Site N)(u:Bool)(l r:List (AuxTx432 N⊕AuxTx432 N))
    (h:actualPortAuxAvoidSite432 x (l++r)):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
        (actualPortAuxWord432 l*actualPortAuxRawBilinear432 x u*actualPortAuxWord432 r)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
        (actualPortAuxWord432 l*actualPortAuxCorrectedBilinear432 x u*actualPortAuxWord432 r) := by
  let C:=actualPortAuxPhysicalCharge432 N
  have hq:∀ p:AuxTx432 N,p.1=x→∀ k,C p k≠0→Sum.inl k∉l++r:=
    fun p hp=>actualPortAuxPhysicalRow432 x l r h p hp
  have hs:∀ α β (a:Fin 3),C (x,β,a) (x,α,a)=actualPortTargetChargeLight432 β α := by
    intro α β a
    simp [C,actualPortAuxPhysicalCharge432,spin,jump_apply,Matrix.kronecker_apply,Matrix.one_apply]
  have hsub:actualPortAuxEvalNativeCore432 C B
      (actualPortAuxWord432 l*(6 • (1:AuxG432 N))*actualPortAuxWord432 r)=
      6*actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 (l++r)) := by
    rw [←Nat.cast_smul_eq_nsmul ℂ,mul_smul_comm,smul_mul_assoc,mul_one,
      ←actualPortAuxWordAppend432,actualPortAuxEvalSmulNativeCore432]
    norm_num
  have hcontact:=actualPortAuxPhysicalContactSix432 u
  let z:=actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 (l++r))
  have hcontact' := congrArg (fun y:ℂ=>y*z) hcontact
  simp only [Finset.sum_mul,mul_assoc] at hcontact'
  have hpairs:∀ α β (a:Fin 3),
      actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*
        (actualPortAuxSigmaNativeCore432 (x,α,a)*actualPortAuxSigmaNativeCore432 (x,β,a))*
        actualPortAuxWord432 r)=
      actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*
        (actualPortGrassGen432 (Sum.inr (x,α,a))*actualPortGrassGen432 (Sum.inr (x,β,a)))*
        actualPortAuxWord432 r)+C (x,β,a) (x,α,a)*z := by
    intro α β a
    exact actualPortAuxSigmaPairInsideNativeCore432 C B (actualPortAuxPhysicalSkew432 N)
      (by
        ext i j
        have ht:=congrFun (congrFun (actualPortAuxPhysicalSquare432 N) i) j
        by_cases hij:i=j
        · subst j; simpa only [Matrix.neg_apply,Matrix.one_apply,if_pos rfl] using ht
        · simpa only [Matrix.neg_apply,Matrix.one_apply,if_neg hij] using ht
      ) hparts (x,α,a) (x,β,a) l r
      (hq (x,α,a) rfl) (hq (x,β,a) rfl)
  unfold actualPortAuxRawBilinear432 actualPortAuxCorrectedBilinear432
  change actualPortAuxEvalNativeCore432 C B _=actualPortAuxEvalNativeCore432 C B _
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    actualPortAuxEvalSumNativeCore432,actualPortAuxEvalSmulNativeCore432,
    hpairs,mul_add,Finset.sum_add_distrib,hs]
  rw [mul_sub,sub_mul,actualPortAuxEvalSubNativeCore432,hsub]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    actualPortAuxEvalSumNativeCore432,actualPortAuxEvalSmulNativeCore432]
  rw [hcontact']
  ring

end
end Paper
#print axioms Paper.actualPortAuxPhysicalContactSix432
#print axioms Paper.actualPortAuxPhysicalBilinear432
