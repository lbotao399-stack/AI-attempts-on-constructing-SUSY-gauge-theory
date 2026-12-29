import XuGap.ActualStationaryPhysicalUnitWind944

/-! Signed positive/negative original physical edge wind before the
native third-direction reflection. Negative deck shift is exactly
minus the wind at the true positive retreat base. -/
namespace XuGap.ActualStationaryPhysicalSignedWind944
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualStationaryPhysicalUnitWind944
open XuGap.ActualFiniteSU2OverlapU01 (Site Config advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativeFundamentalDeckWord944
open XuGap.ActualStationaryFundamentalDeckWord944
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryReflectedBandWidth948
local notation "AWind" => XuGap.ActualStationaryAPSpinCocycle948.wind
noncomputable section
variable {n:ℕ} [NeZero n]

theorem originalSite_advance_step (x:Site n) (i:Fin 4):
    originalSite (advance x i)=torusShift n (originalSite x) (Pi.single i (1:ℤ)):=by
  rw [originalSite_literal,originalSite_literal]
  funext j
  fin_cases i <;> fin_cases j <;> simp [advance,torusShift,Pi.single_apply]

theorem actualNegativeWind (hn:2≤n) (x:Site n) (i:Fin 4):
    AWind (originalSite x) (-Pi.single i (1:ℤ))= -wind (retreat x i) i:=by
  have hstep:=originalSite_advance_step (retreat x i) i
  rw [back_forward] at hstep
  funext j
  have h:=XuGap.ActualStationaryAPSpinCocycle948.wind_add (originalSite (retreat x i))
    (Pi.single i (1:ℤ)) (-Pi.single i (1:ℤ)) j
  rw [add_neg_cancel,XuGap.ActualStationaryAPSpinCocycle948.wind_zero,←hstep] at h
  have hpos:=actualPositiveWind hn (retreat x i) i
  rw [hpos] at h
  exact eq_neg_of_add_eq_zero_right h.symm

def physicalDelta (s:Step):Index:=
  if (turnStep s).2 then Pi.single (turnStep s).1 (1:ℤ) else -Pi.single (turnStep s).1 (1:ℤ)

theorem turnedStep_displacement (s:Step):turnA (stepVector s)=physicalDelta s:=by
  rcases s with ⟨i,b⟩
  fin_cases i <;> cases b <;> funext j <;> fin_cases j <;>
    simp [turnA,stepVector,physicalDelta,turnStep,XuGap.ActualMagneticSignedPaths.opposite,Pi.single_apply]

theorem actualSignedDeckWind (hn:2≤n) (A:Config n) (x:FlatSite n) (s:Step):
    (if (actualDeckEdge A x s).forward then (actualDeckEdge A x s).w else -(actualDeckEdge A x s).w)=
      AWind (originalSite ((neutralSite n).symm x)) (turnA (stepVector s)):=by
  rw [turnedStep_displacement]
  by_cases hs:(turnStep s).2=true
  · simp only [actualDeckEdge,forwardQuery,physicalDelta,hs,if_true]
    exact (actualPositiveWind hn _ _).symm
  · have hf:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    simp only [actualDeckEdge,forwardQuery,physicalDelta,hf,Bool.false_eq_true,if_false]
    exact (actualNegativeWind hn _ _).symm

end
end XuGap.ActualStationaryPhysicalSignedWind944
#print axioms XuGap.ActualStationaryPhysicalSignedWind944.originalSite_advance_step
#print axioms XuGap.ActualStationaryPhysicalSignedWind944.actualNegativeWind
#print axioms XuGap.ActualStationaryPhysicalSignedWind944.turnedStep_displacement
#print axioms XuGap.ActualStationaryPhysicalSignedWind944.actualSignedDeckWind
