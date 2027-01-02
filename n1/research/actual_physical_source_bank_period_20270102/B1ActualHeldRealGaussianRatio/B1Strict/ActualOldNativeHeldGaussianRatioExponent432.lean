import ActualOldNativeHeldFullAffineCoordinate432
import ActualOldNativeActiveInversePhysical432
import ActualOldNativeSelectedAffineEnergy432
import ActualOldNativeAffineQuadraticShift432
import XuGap.OriginalMarkedGaussianProbability944
/-! Actual held affine energy divided by the exact original
unscaled active Gaussian. The residual uses the true original
full selected mean and covariance; no global stationarity or
new fit is assumed. Inactive identity preserves full precision
on active coordinates, so the exact E=GC−I ratio source applies. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local notation "G"=>Link n×Fin 3
theorem actualOldNativeHeldGaussianRatioExponent432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hC:(actualSymCovariance (fullSelectedGram w A) O).PosDef)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i)(y:ℝ)(hy:0<y)(z:I→ℝ):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let GG:=fullSelectedGram w A
    let j:=fullSelectedSource w A
    let μ:=actualFullMean GG O j
    let C:=actualSymCovariance GG O
    let zz:=actualOldNativeActiveZeroExtension432 w.active e z
    (-y*(actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A g z)-
      actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A 0 (fun _=>0)))+
        originalRealQuadratic944 (w.cov A)⁻¹ z/2=
      -y*g*(zz⬝ᵥ(GG*ᵥμ+j))+(zz⬝ᵥ((C⁻¹-GG)*ᵥzz))/2) := by
  intro g GG j μ C zz
  have hμ(x:G)(hx:x∉w.active):μ x=0:=actualOldNativeFullSelectedMeanInactive432 w A hG O x hx
  have hz(x:G)(hx:x∉w.active):zz x=0:=by simp [zz,actualOldNativeActiveZeroExtension432,hx]
  have ha(x:G)(hx:x∉w.active):(μ+g•zz) x=0:=by simp [hμ x hx,hz x hx]
  have hHeld:=actualOldNativeHeldFullAffineCoordinate432 w A O hG hO e he g z
  have hMean:actualHeldCoordinate w A 0 (fun _=>0)=μ:=by
    rw [actualOldNativeHeldFullAffineCoordinate432 w A O hG hO e he]
    simp <;> rfl
  have hSym:GGᵀ=GG:=by
    ext i j
    have h:=congrArg (fun Q:Matrix G G ℝ=>Q i j) hG.1
    simpa only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial] using h
  have hShift:=actualOldNativeAffineQuadraticShift432 GG hSym j μ zz g
  have hdiff:actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A g z)-
      actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A 0 (fun _=>0))=
        g*(zz⬝ᵥ(GG*ᵥμ+j))+g^2/2*(zz⬝ᵥ(GG*ᵥzz)):=by
    rw [hHeld,hMean,actualOldNativeSelectedAffineEnergyExpansion432 w A _ ha,
      actualOldNativeSelectedAffineEnergyExpansion432 w A _ hμ]
    change _=_
    linarith
  have hQ:originalRealQuadratic944 (w.cov A)⁻¹ z=zz⬝ᵥ(C⁻¹*ᵥzz):=by
    unfold originalRealQuadratic944
    rw [actualOldNativeActiveInversePhysical432 w A O hG hC hO e he]
    rw [actualOldNativeActiveZeroExtensionQuadratic432 w.active e z (C⁻¹)]
    simp only [he,star_trivial]
    rfl
  have hg2:y*g^2=1:=by
    dsimp [g]
    rw [inv_pow,Real.sq_sqrt hy.le,mul_inv_cancel₀ hy.ne']
  rw [hdiff,hQ,Matrix.sub_mulVec,dotProduct_sub]
  calc
    _= -y*g*(zz⬝ᵥ(GG*ᵥμ+j))+(zz⬝ᵥ(C⁻¹*ᵥzz))/2-(y*g^2)/2*(zz⬝ᵥ(GG*ᵥzz)):=by ring
    _=_:=by rw [hg2];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldGaussianRatioExponent432
