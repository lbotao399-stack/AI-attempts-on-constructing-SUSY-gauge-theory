import XuGap.NativeGWInterpolatedLowRank947
import XuGap.NativeGWPatchRank947
import XuGap.NativeGWOCCBinding947
import XuGap.ActualNativeBandPatchEnergy
import XuGap.ActualNativePatchEnergy
namespace XuGap.NativeGWActualInterpolatedRank947
noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativeGWInterpolatedLowRank947 XuGap.NativeGWPatchRank947 XuGap.NativeGWIndex947 XuGap.NativeGWOCCBinding947 XuGap.NativeGWMatrixProjection947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativeOccupiedComparison
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeBandPatchEnergy XuGap.ActualNativePatchEnergy

/-- Actual unperturbed reference six/two low counts with a separate
perturbed opposite gap. The two comparison matrices are the same
native transported stencil at the respective physical link fields. -/
theorem actualOccupied_interpolated_paired_rank (n:ℕ) [NeZero n] (k:ℕ)
    (V0 V:ActualNativeTorusWeight.Site n→ActualMagneticSignedPaths.Step→ActualNativePhysicalSignPath.ColorMat)
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:F.IsHermitian) (hFF:F*F=F)
    (a c e d cOpp:ℝ) (hc:0≤c) (hc1:c<1) (hcOpp:0<cOpp)
    (he:0≤e) (hd:0≤d) (hgap1:a+e<c)
    (LP:Submodule ℂ (actualPlus n)) (LQ:Submodule ℂ (actualPlus n)ᗮ) (p q:ℕ)
    (hLP:∀ u∈LP,‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤a*‖u‖)
    (hLQ:∀ u∈LQ,‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤a*‖u‖)
    (hLPp:p≤Module.finrank ℂ LP) (hLQq:q≤Module.finrank ℂ LQ)
    (hUpperP:∀ W:Submodule ℂ (actualPlus n),(∀ u∈W,‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤(c+e)*‖u‖)→Module.finrank ℂ W≤p)
    (hUpperQ:∀ W:Submodule ℂ (actualPlus n)ᗮ,(∀ u∈W,‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤(c+e)*‖u‖)→Module.finrank ℂ W≤q)
    (hOpp:∀ u:(actualPlus n)ᗮ,(cOpp+d)*‖u‖≤‖Matrix.toEuclideanLin (bandMatrix n k V) (u:Euc (FullIndex n))‖)
    (hError0:∀ v:FullIndex n→ℂ,∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k V0).mulVec v i‖^2≤e^2*∑ i,‖v i‖^2)
    (hError:∀ v:FullIndex n→ℂ,∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k V).mulVec v i‖^2≤d^2*∑ i,‖v i‖^2):
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (occupiedHalfOverlap n F)))+q=p:=by
  let D:=Matrix.toEuclideanLin (occupiedHalfOverlap n F)
  let T:=Matrix.toEuclideanLin (bandMatrix n k V)
  let T0:=Matrix.toEuclideanLin (bandMatrix n k V0)
  have heq:D=nativeHalf (actualPlus n) (actualOcc F):=by
    apply LinearMap.ext
    intro x
    exact nativeOccupied_half_eq n F hF hFF x
  have hdiff (u:Euc (FullIndex n)):‖D u-T u‖≤d*‖u‖:=
    matrix_raw_energy_norm _ _ d hd hError u
  have hdiff0 (u:Euc (FullIndex n)):‖D u-T0 u‖≤e*‖u‖:=
    matrix_raw_energy_norm _ _ e he hError0 u
  have hOpp' (u:(actualPlus n)ᗮ):cOpp*‖u‖≤‖D (u:Euc (FullIndex n))‖:=by
    have h:=hOpp u
    have hh:=norm_sub_le (D (u:Euc (FullIndex n))) (D (u:Euc (FullIndex n))-T (u:Euc (FullIndex n)))
    rw [sub_sub_cancel] at hh
    have hd' := hdiff (u:Euc (FullIndex n))
    change (cOpp+d)*‖u‖≤‖T (u:Euc (FullIndex n))‖ at h
    change ‖D (u:Euc (FullIndex n))-T (u:Euc (FullIndex n))‖≤d*‖u‖ at hd'
    linarith
  rw [heq] at hOpp' hdiff0
  change Module.finrank ℂ (LinearMap.ker D)+q=p
  rw [heq]
  exact nativeHalf_interpolated_paired_rank _ _ T0 a c e cOpp hc hc1 hcOpp hgap1 LP LQ p q
    hLP hLQ hLPp hLQq hUpperP hUpperQ hdiff0 hOpp'


end
end XuGap.NativeGWActualInterpolatedRank947
#print axioms XuGap.NativeGWActualInterpolatedRank947.actualOccupied_interpolated_paired_rank
