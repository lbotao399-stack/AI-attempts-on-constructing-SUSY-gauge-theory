import XuGap.NativeActualReflectedBackLink947
namespace XuGap.NativeActualBackLinkSU947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativePSU2947 XuGap.NativePActualLift947
open XuGap.NativeMagneticSampling947 XuGap.NativeMagneticAdmissibleLift947 XuGap.NativeReflectedP947
open XuGap.NativeActualDeckFrame947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeReflectedPeriodizedEdge947 XuGap.NativeReflectedDeck947
open XuGap.NativeReflectedGrid947 XuGap.ActualMagneticSignedPaths XuGap.NativeSmoothBandRealDenom947

theorem actualDeckFrame_SU (n:ℕ) (base:Vec→U) (hb:∀ x,SU (base x)) (z:Alias):
    SU (actualDeckFrame n base z):=nativeFrame_SU base hb _ _

theorem forwardLift_SU (n:ℕ) (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x)) (z:Alias) (i:Fin 4):
    SU (forwardLift n eps base z i):=by
  unfold forwardLift framedLink
  exact SU_mul (SU_mul (actualDeckFrame_SU n base hb _) (forwardReferenceLink_SU _ _ _ _))
    (SU_inv (actualDeckFrame_SU n base hb _))

theorem backLift_SU (n:ℕ) (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x)) (z:Alias) (a:Step):
    SU (backLift n eps base z a):=by
  rcases a with ⟨i,b⟩
  cases b
  · exact forwardLift_SU n eps base hb _ _
  · exact SU_inv (forwardLift_SU n eps base hb _ _)

theorem actual_periodized_back_SU (n:ℕ) (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x))
    (x:Grid n) (a:Step):SU (periodizedBackLink n (backLift n eps base) x a):=by
  unfold periodizedBackLink
  exact SU_mul (backLift_SU n eps base hb _ _) (gamma_SU _)

theorem actual_periodized_backR_SU (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x))
    (x:Grid n) (a:Step):SU (periodizedBackLink n (backLiftR n eps base) x a):=by
  rw [actual_periodized_back_reflect]
  exact actual_periodized_back_SU n eps base hb _ _

end
end XuGap.NativeActualBackLinkSU947
#print axioms XuGap.NativeActualBackLinkSU947.actualDeckFrame_SU
#print axioms XuGap.NativeActualBackLinkSU947.forwardLift_SU
#print axioms XuGap.NativeActualBackLinkSU947.backLift_SU
#print axioms XuGap.NativeActualBackLinkSU947.actual_periodized_back_SU
#print axioms XuGap.NativeActualBackLinkSU947.actual_periodized_backR_SU
