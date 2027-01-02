import ActualOldNativeHeldComplexPhysicalReweight432
/-! Exact external complex beta held ratio relative to the real
comparison precision (Re beta / y)*C^{-1} of the SAME covariance C.
The leftover precision term is purely imaginary, hence unit modulus.
No separate Gaussian fit, no dropping the analytic phase. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeComplexComparisonPhaseNorm432(β:ℂ)(g q:ℝ):
    ‖Complex.exp (((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2)‖=1:=by
  rw [Complex.norm_exp]
  have h:(((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2).re=0:=by
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re,pow_two]
  rw [h,Real.exp_zero]

theorem actualOldNativeComplexComparisonReweight432(y g d q a b:ℝ)(h:g^2*y=1)
    (hReal:-y*d+q/2= -y*g*a+b/2)(β:ℂ):
    -β*(d:ℂ)+(β.re:ℂ)*(g:ℂ)^2*(q:ℂ)/2=
      -β*(g:ℂ)*(a:ℂ)+β*(g:ℂ)^2/2*(b:ℂ)+((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2:=by
  have hC:(g:ℂ)^2*(y:ℂ)=1:=by exact_mod_cast h
  have hβ:β*(g:ℂ)^2*(y:ℂ)=β:=by rw [mul_assoc,hC,mul_one]
  have hr:-(y:ℂ)*(d:ℂ)+(q:ℂ)/2= -(y:ℂ)*(g:ℂ)*(a:ℂ)+(b:ℂ)/2:=by exact_mod_cast hReal
  calc
    _=-(β*(g:ℂ)^2*(y:ℂ))*(d:ℂ)+(β.re:ℂ)*(g:ℂ)^2*(q:ℂ)/2:=by rw [hβ]
    _=β*(g:ℂ)^2*(-(y:ℂ)*(d:ℂ)+(q:ℂ)/2)+((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2:=by ring
    _=β*(g:ℂ)^2*(-(y:ℂ)*(g:ℂ)*(a:ℂ)+(b:ℂ)/2)+((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2:=by rw [hr]
    _=-(β*(g:ℂ)^2*(y:ℂ))*(g:ℂ)*(a:ℂ)+β*(g:ℂ)^2/2*(b:ℂ)+((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2:=by ring
    _=_:=by rw [hβ]

variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local notation "G" => Link n×Fin 3
theorem actualOldNativeHeldComplexRealComparison432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hC:(actualSymCovariance (fullSelectedGram w A) O).PosDef)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i)(y:ℝ)(hy:0<y)(β:ℂ)(z:I→ℝ):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let GG:=fullSelectedGram w A
    let j:=fullSelectedSource w A
    let μ:=actualFullMean GG O j
    let C:=actualSymCovariance GG O
    let zz:=actualOldNativeActiveZeroExtension432 w.active e z
    let d:=actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A g z)-
      actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A 0 (fun _=>0))
    let q:=originalRealQuadratic944 (w.cov A)⁻¹ z
    (-β*(d:ℂ)+(β.re:ℂ)*(g:ℂ)^2*(q:ℂ)/2=
      -β*(g:ℂ)*((zz⬝ᵥ(GG*ᵥμ+j):ℝ):ℂ)+
      β*(g:ℂ)^2/2*((zz⬝ᵥ((C⁻¹-GG)*ᵥzz):ℝ):ℂ)+
      ((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2)∧
    ‖Complex.exp (((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2)‖=1:=by
  intro g GG j μ C zz d q
  refine ⟨?_,actualOldNativeComplexComparisonPhaseNorm432 β g q⟩
  apply actualOldNativeComplexComparisonReweight432 y g d q (zz⬝ᵥ(GG*ᵥμ+j)) (zz⬝ᵥ((C⁻¹-GG)*ᵥzz))
  · dsimp [g]
    rw [inv_pow,Real.sq_sqrt hy.le,inv_mul_cancel₀ hy.ne']
  · exact actualOldNativeHeldGaussianRatioExponent432 w A O hG hC hO e he y hy z
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexComparisonPhaseNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldComplexRealComparison432
