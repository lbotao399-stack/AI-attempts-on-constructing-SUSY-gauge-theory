import OriginalActualPhysicalWindowResidual851
import OriginalActualResolventExponential851
import OriginalActualNativeInverseShell851
import OriginalActualPhysicalWindowDecay851
import Mathlib.Tactic

/-! Literal full and actual own-window inverses use the SAME
uniform original selected Gram floors and physical row weights.
Zero outside true own window. Source-only. -/
namespace XuGap.ActualPhysicalWindowResidual851
open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
  ActualPrincipalWeightedDefect851 ActualResolventExponential851
  ActualNativeInverseShell851 ActualNativeFaceSelectorBall851
  ActualPhysicalWindowDecay851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]

def actualOldRatioInverseRate432 (m M ρ B:ℝ):ℝ:=
  splitRate ρ (1+B/M) ((M-m)/M)

def actualOldRatioInversePrice432 (m M ρ B:ℝ):ℝ:=
  M⁻¹*splitConstant ρ (1+B/M) ((M-m)/M)

theorem actualOldRatioInverseRatePositive432 (m M ρ B:ℝ)
    (hm:0<m)(hM:m<M)(hρ:0<ρ)(hB:0≤B):
    0<actualOldRatioInverseRate432 m M ρ B:=by
  have hMp:=hm.trans hM
  exact actualSplitRatePositive ρ (1+B/M) ((M-m)/M) hρ
    (by linarith [div_nonneg hB hMp.le]) (div_pos (by linarith) hMp)
    ((div_lt_iff₀ hMp).mpr (by linarith))

theorem actualOldRatioInversePriceNonnegative432 (m M ρ B:ℝ)
    (hm:0<m)(hM:m<M)(hρ:0<ρ)(hB:0≤B):
    0≤actualOldRatioInversePrice432 m M ρ B:=by
  have hMp:=hm.trans hM
  have hW:1≤1+B/M:=by linarith [div_nonneg hB hMp.le]
  have hL:0≤Real.log (1+B/M):=Real.log_nonneg hW
  have hq:0<1-(M-m)/M:=by
    have hh: (M-m)/M<1:=(div_lt_iff₀ hMp).mpr (by linarith)
    linarith
  unfold actualOldRatioInversePrice432 splitConstant splitAlpha
  positivity

theorem actualOldRatioFullInverseEntryDecay432
    (A:Matrix G G ℝ)(m M ρ B:ℝ)(hm:0<m)(hM:m<M)(hρ:0<ρ)(hB:0≤B)
    (hL:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ)(hzero:∀i,d i i=0)(hd:∀i j,0≤d i j)
    (htri:∀i j k,d i j≤d i k+d k j)
    (hrow:∀i,∑j:G,weightAbs d ρ A i j≤B)(i j:G):
    |A⁻¹ i j|≤actualOldRatioInversePrice432 m M ρ B*
      Real.exp (-actualOldRatioInverseRate432 m M ρ B*d i j):=by
  letI:Nonempty G:=⟨i⟩
  simpa [actualOldRatioInversePrice432,actualOldRatioInverseRate432] using
    actualResolventUniformExp A m M 0 hm hM (by norm_num) hL hU d ρ B hρ hB
      hzero hd htri hrow i j

theorem actualOldRatioOwnWindowEntryDecay432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m M ρ B:ℝ)
    (hm:0<m)(hM:m<M)(hρ:0<ρ)(hB:0≤B)
    (hL:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ)(hzero:∀i,d i i=0)(hd:∀i j,0≤d i j)
    (htri:∀i j k,d i j≤d i k+d k j)
    (hrow:∀i,∑j:G,weightAbs d ρ A i j≤B)(i j:G):
    |actualRtilde A O 0 i j|≤actualOldRatioInversePrice432 m M ρ B*
      Real.exp (-actualOldRatioInverseRate432 m M ρ B*d i j):=by
  classical
  by_cases hi:i∈O.patch j
  · let e:=O.embed j
    have hP:=actualPrincipalBounds A e m M hL hU
    have h:=actualOldRatioFullInverseEntryDecay432 (actualWindow A e) m M ρ B hm hM hρ hB
      hP.1 hP.2 (fun x y=>d (e x) (e y))
      (fun x=>hzero _) (fun x y=>hd _ _) (fun x y z=>htri _ _ _)
      (actualWindowWeightedRow A e d ρ B hrow) ⟨i,hi⟩ (O.index j)
    simpa [actualRtilde,hi,actualLocalGram,e,NativeWindowRoster.embed,NativeWindowRoster.index] using h
  · rw [actualExteriorColumn A O 0 j i hi,abs_zero]
    exact mul_nonneg (actualOldRatioInversePriceNonnegative432 m M ρ B hm hM hρ hB) (Real.exp_nonneg _)

end
end XuGap.ActualPhysicalWindowResidual851
#print axioms XuGap.ActualPhysicalWindowResidual851.actualOldRatioFullInverseEntryDecay432
#print axioms XuGap.ActualPhysicalWindowResidual851.actualOldRatioOwnWindowEntryDecay432
