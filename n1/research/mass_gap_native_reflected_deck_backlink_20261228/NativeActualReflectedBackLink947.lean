import XuGap.NativeActualDeckFrame947
import XuGap.NativeReflectedPeriodizedEdge947
namespace XuGap.NativeActualReflectedBackLink947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativeMagneticSampling947
open XuGap.NativeMagneticAdmissibleLift947 XuGap.NativeReflectedP947
open XuGap.NativeReflectedLiftConjugacy947 XuGap.NativeActualDeckFrame947
open XuGap.NativeReflectedBandVector947 XuGap.NativeReflectedPath947
open XuGap.NativeReflectedPeriodizedEdge947 XuGap.ActualMagneticSignedPaths
open XuGap.MagneticMixedDerivatives947 XuGap.NativeSmoothBandRealDenom947

def pstep (i:Fin 4):Alias:=stepVector (i,true)

theorem pstep_reflect_same (i:Fin 4) (hi:i≠2):reflAlias (pstep i)=pstep i:=by
  unfold pstep
  rw [←reflStep_vector]
  simp [reflStep,hi]

theorem pstep_reflect_axis2:reflAlias (pstep 2)= -(pstep 2):=by
  have h:=reflStep_vector (2,true)
  change stepVector (2,false)=reflAlias (pstep 2) at h
  rw [←h]
  funext i
  by_cases hi:i=2 <;> simp [pstep,stepVector,hi]

theorem reflAlias_neg_local (z:Alias):reflAlias (-z)=-reflAlias z:=by
  funext i
  by_cases hi:i=2 <;> simp [reflAlias,hi]

def actualH (n:ℕ):ℝ:=1/(n:ℝ)

def forwardLift (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (i:Fin 4):U:=
  framedLink (actualDeckFrame n base z)
    (forwardReferenceLink eps (actualH n) i (gridVec n z))
    (actualDeckFrame n base (z+pstep i))

def forwardLiftR (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (i:Fin 4):U:=
  framedLink (actualDeckFrameR n base z)
    (forwardReflectedLink eps (actualH n) i (gridVec n z))
    (actualDeckFrameR n base (z+pstep i))

theorem gridVec_step (n:ℕ) [NeZero n] (z:Alias) (i:Fin 4):
    gridVec n (z+pstep i)=gridVec n z+actualH n • e i:=by
  funext j
  by_cases hj:j=i <;> simp [gridVec,pstep,stepVector,actualH,e,Pi.single_apply,hj,add_div]

theorem forwardLift_twist (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (z k:Alias) (i:Fin 4):
    forwardLift n eps base (z+(n:ℤ) • k) i=
      gamma k*forwardLift n eps base z i*(gamma k)⁻¹:=by
  unfold forwardLift
  rw [show z+(n:ℤ) • k+pstep i=(z+pstep i)+(n:ℤ) • k by abel,
    actualDeckFrame_shift,actualDeckFrame_shift,gridVec_shift,forwardReferenceLink_shift,
    gridVec_step]
  unfold framedLink
  group

theorem forwardLift_reflect_same (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (i:Fin 4) (hi:i≠2):
    forwardLiftR n eps base z i=forwardLift n eps base (reflAlias z) i:=by
  unfold forwardLiftR forwardLift actualDeckFrameR forwardReflectedLink
  rw [←gridVec_reflect,reflAlias_add,pstep_reflect_same i hi]

theorem forwardLift_reflect_axis2 (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias):
    forwardLiftR n eps base z 2=(forwardLift n eps base (reflAlias z-pstep 2) 2)⁻¹:=by
  unfold forwardLiftR forwardLift actualDeckFrameR forwardReflectedLink
  rw [forwardReference_axis2_identity,forwardReference_axis2_identity,reflAlias_add,pstep_reflect_axis2]
  rw [show reflAlias z + -pstep 2=reflAlias z-pstep 2 by abel,
    sub_add_cancel]
  unfold framedLink
  group

def backLift (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (a:Step):U:=
  if a.2 then (forwardLift n eps base z a.1)⁻¹ else forwardLift n eps base (z-pstep a.1) a.1

def backLiftR (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (a:Step):U:=
  if a.2 then (forwardLiftR n eps base z a.1)⁻¹ else forwardLiftR n eps base (z-pstep a.1) a.1

theorem backLift_twist (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (z k:Alias) (a:Step):
    backLift n eps base (z+(n:ℤ) • k) a=gamma k*backLift n eps base z a*(gamma k)⁻¹:=by
  rcases a with ⟨i,b⟩
  cases b
  · simp only [backLift,if_false,Bool.false_eq_true]
    rw [show z+(n:ℤ) • k-pstep i=(z-pstep i)+(n:ℤ) • k by abel,forwardLift_twist]
  · simp only [backLift,if_true]
    rw [forwardLift_twist]
    group

theorem backLift_reflect (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (a:Step):
    backLiftR n eps base z a=backLift n eps base (reflAlias z) (reflStep a):=by
  rcases a with ⟨i,b⟩
  by_cases hi:i=2
  · subst i
    cases b
    · simp only [backLiftR,backLift,reflStep,if_pos rfl,opposite,Bool.not_false,Bool.false_eq_true,if_false,if_true]
      have he:reflAlias (z-pstep 2)=reflAlias z+pstep 2:=by
        rw [sub_eq_add_neg,reflAlias_add,reflAlias_neg_local,pstep_reflect_axis2,neg_neg]
      rw [forwardLift_reflect_axis2,he,add_sub_cancel_right]
    · simp only [backLiftR,backLift,reflStep,if_pos rfl,opposite,Bool.not_true,Bool.false_eq_true,if_false,if_true]
      rw [forwardLift_reflect_axis2,inv_inv]
  · cases b
    · simp only [backLiftR,backLift,reflStep,hi,Bool.false_eq_true,if_false]
      rw [forwardLift_reflect_same _ _ _ _ i hi,sub_eq_add_neg,reflAlias_add,reflAlias_neg_local,pstep_reflect_same i hi]
      rfl
    · simp only [backLiftR,backLift,reflStep,hi,if_false,if_true]
      rw [forwardLift_reflect_same _ _ _ _ i hi]

/-- The true finite reflected fundamental edge including original
endpoint deck adjustment, no new periodic charged-section frame. -/
theorem actual_periodized_back_reflect (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (x:NativeReflectedGrid947.Grid n) (a:Step):
    periodizedBackLink n (backLiftR n eps base) x a=
      periodizedBackLink n (backLift n eps base) (NativeReflectedGrid947.rGrid x) (reflStep a):=
  periodizedBackLink_reflect n _ _ (backLift_reflect n eps base) (backLift_twist n eps base) x a

end
end XuGap.NativeActualReflectedBackLink947
#print axioms XuGap.NativeActualReflectedBackLink947.pstep_reflect_same
#print axioms XuGap.NativeActualReflectedBackLink947.pstep_reflect_axis2
#print axioms XuGap.NativeActualReflectedBackLink947.reflAlias_neg_local
#print axioms XuGap.NativeActualReflectedBackLink947.gridVec_step
#print axioms XuGap.NativeActualReflectedBackLink947.forwardLift_twist
#print axioms XuGap.NativeActualReflectedBackLink947.forwardLift_reflect_same
#print axioms XuGap.NativeActualReflectedBackLink947.forwardLift_reflect_axis2
#print axioms XuGap.NativeActualReflectedBackLink947.backLift_twist
#print axioms XuGap.NativeActualReflectedBackLink947.backLift_reflect
#print axioms XuGap.NativeActualReflectedBackLink947.actual_periodized_back_reflect
