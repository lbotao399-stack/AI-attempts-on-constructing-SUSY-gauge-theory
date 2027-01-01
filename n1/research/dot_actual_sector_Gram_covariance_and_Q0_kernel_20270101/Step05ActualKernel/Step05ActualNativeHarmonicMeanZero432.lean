import Step05ActualNativeClosedCochain432
import Step05ActualNativeRawRootedFlat432

/-! Periodic coarse derivative cannot cancel a nonzero constant
harmonic line. Summing all coarse sites gives zero exact gradient.
The remaining coarse frame is then a single constant. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {m:ℕ}[NeZero m]

def rawTopNativeAdvanceEquiv432(j:Fin 4):Site m≃Site m where
  toFun x:=advance x j
  invFun x:=retreat x j
  left_inv x:=retreat_advance x j
  right_inv x:=advance_retreat x j

theorem rawTopNativeHarmonicMeanZero432(L:ℝ)(hL:0<L)(χ:Site m→ℝ)(H:Fin 4→ℝ)
    (h:∀y j,χ y-χ (advance y j)+L*H j=0):
    (∀j,H j=0)∧∀x y,χ x=χ y:=by
  have hH:∀j,H j=0:=by
    intro j
    have hsum:∑y:Site m,(χ y-χ (advance y j)+L*H j)=0:=by simp [h]
    have hperm:∑y:Site m,χ (advance y j)=∑y:Site m,χ y:=
      Fintype.sum_equiv (rawTopNativeAdvanceEquiv432 j) _ _ (fun _=>rfl)
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hperm,sub_self,zero_add,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hsum
    have hm:0<(Fintype.card (Site m):ℝ):=by positivity
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hm.ne')).resolve_left hL.ne'
  refine ⟨hH,?_⟩
  have hstep:∀x j,χ (advance x j)=χ x:=by
    intro x j
    have hh:=h x j
    rw [hH j,mul_zero,add_zero] at hh
    linarith
  have hpath:∀x (p:List (Fin 4)),χ (pathEnd x p)=χ x:=by
    intro x p
    induction p generalizing x with
    | nil=>rfl
    | cons j p ih=>simp only [pathEnd,ih,hstep]
  intro x y
  obtain ⟨d,hd⟩:∃d:Site m,rawTopNativeSiteAdd432 x d=y:=(rawTopNativeSiteTranslateEquiv432 x).surjective y
  have hh:=hpath x (rawTopNativeDisplacementPath432 d)
  rw [rawTopNativeDisplacementEnd432,hd] at hh
  exact hh.symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeHarmonicMeanZero432
