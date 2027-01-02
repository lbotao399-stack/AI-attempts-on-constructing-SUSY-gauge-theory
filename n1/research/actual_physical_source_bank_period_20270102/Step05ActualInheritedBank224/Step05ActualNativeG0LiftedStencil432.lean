import Step05ActualNativeG0Stencil432
import Step05ActualNativeLiftedBasisNoAlias432

/-! Exact original G0 nearest-neighbor entry on fixed lifted fine
coordinates. The period is removed only when the numbered actual
row, column, and the original eight predecessor/advance reads fit
one genuine finite noalias box. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
variable (N:ℕ+)
local instance gLiftN:NeZero N.val:=⟨N.ne_zero⟩
local instance gLiftDec:DecidableEq (RawTopOriginalGaugeSite432 N):=Classical.decEq _

def rawTopNativeLiftedGaugeSlot432(z:LiftVector)(c:Fin 3):RawTopOriginalGaugeSite432 N:=
  (rawTopNativePeriodizeLiftSite432 (n:=N.val) z,c)

theorem rawTopNativeLiftedGaugeBasisRead432(P:ℕ)(hP:2*P<N.val)(x z:LiftVector)(c d:Fin 3)
    (hx:∀i,|x i|≤(P:ℤ))(hz:∀i,|z i|≤(P:ℤ)):
    ((Pi.single (rawTopNativeLiftedGaugeSlot432 N z d) (1:ℝ)) : RawTopOriginalGaugeSite432 N→ℝ) (rawTopNativeLiftedGaugeSlot432 N x c)=
      if x=z∧c=d then 1 else 0:=by
  classical
  have he:rawTopNativeLiftedGaugeSlot432 N x c=rawTopNativeLiftedGaugeSlot432 N z d↔x=z∧c=d:=by
    constructor
    · intro h
      exact ⟨rawTopNativeLiftSiteNoAlias432 P hP x z hx hz (congrArg Prod.fst h),congrArg Prod.snd h⟩
    · rintro ⟨rfl,rfl⟩;rfl
  simp [Pi.single_apply,he]

theorem rawTopNativeG0LiftedStencil432(step:ActualOrdinaryHistoryStep)(P:ℕ)(hn:2*P<N.val)
    (x z:LiftVector)(c d:Fin 3)(hx:∀i,|x i|≤(P:ℤ))(hz:∀i,|z i|≤(P:ℤ))
    (hNbr:∀s:Step,∀i,|rawTopNativeLiftedStepEnd432 x s i|≤(P:ℤ)):
    rawTopOriginalG0432 N step (rawTopNativeLiftedGaugeSlot432 N x c) (rawTopNativeLiftedGaugeSlot432 N z d)=
      ((step.L:ℝ)⁻¹)^2*(if x=z∧c=d then 1 else 0)+
        ∑j:Fin 4,(2*(if x=z∧c=d then 1 else 0)-
          (if rawTopNativeLiftedStepEnd432 x (.inl j)=z∧c=d then 1 else 0)-
          (if rawTopNativeLiftedStepEnd432 x (.inr j)=z∧c=d then 1 else 0)):=by
  classical
  let v:RawTopOriginalGaugeSite432 N→ℝ:=Pi.single (rawTopNativeLiftedGaugeSlot432 N z d) 1
  have h:=rawTopNativeG0LiteralStencil432 N step v (rawTopNativeLiftedGaugeSlot432 N x c)
  have hL:(rawTopOriginalG0432 N step*ᵥv) (rawTopNativeLiftedGaugeSlot432 N x c)=
      rawTopOriginalG0432 N step (rawTopNativeLiftedGaugeSlot432 N x c) (rawTopNativeLiftedGaugeSlot432 N z d):=by
    simp [Matrix.mulVec,dotProduct,v,Pi.single_apply,eq_comm]
  rw [hL] at h
  have h0:v (rawTopNativeLiftedGaugeSlot432 N x c)=(if x=z∧c=d then 1 else 0):=
    rawTopNativeLiftedGaugeBasisRead432 N P hn x z c d hx hz
  have hS(s:Step):v (stepEnd (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) s,c)=
      (if rawTopNativeLiftedStepEnd432 x s=z∧c=d then 1 else 0):=by
    rw [←rawTopNativePeriodizedStepEnd432]
    exact rawTopNativeLiftedGaugeBasisRead432 N P hn _ z c d (hNbr s) hz
  rw [h0] at h
  have hPlus(j:Fin 4):v (advance (rawTopNativeLiftedGaugeSlot432 N x c).1 j,(rawTopNativeLiftedGaugeSlot432 N x c).2)=
      (if rawTopNativeLiftedStepEnd432 x (.inl j)=z∧c=d then 1 else 0):=hS (.inl j)
  have hMinus(j:Fin 4):v (retreat (rawTopNativeLiftedGaugeSlot432 N x c).1 j,(rawTopNativeLiftedGaugeSlot432 N x c).2)=
      (if rawTopNativeLiftedStepEnd432 x (.inr j)=z∧c=d then 1 else 0):=hS (.inr j)
  simp_rw [hPlus,hMinus] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0LiftedStencil432
