import ActualOldCompleteUsedGaussianDensity432
import ActualLemma11UsedMarginalExtraction432

/-! Exact all-coordinate ambient integral of one original Used
observer. The map is the literal used/unused coordinate
permutation; hMP/hInt are the actual product-Lebesgue split
and true absolute integrability receipts, not Gaussian
independence. No separate covariance inverse or resampling. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I G RR:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype RR]
variable (w:Windows I G)(rows:Rows G RR)(Used:Finset I)(y:ℝ)(β:ℂ)
variable (hy:0<y)(hβ:0<β.re)(hCov:(w.cov rows).PosDef)
local notation "U"=>↥Used
local notation "V"=>{i:I//i∉Used}
local notation "Q"=>y⁻¹•(w.cov rows)⁻¹
local notation "QU"=>actualHeldLocalPrecision w rows Used y

def actualOldRatioUsedAmbientSplit432(p:(U→ℝ)×(V→ℝ)):I→ℝ:=
  Sum.elim p.1 p.2 ∘ (actualUsedUnusedEquiv Used).symm

def actualOldRatioUsedObserverRestrict432(z:I→ℝ):U→ℝ:=fun i=>z i.val

theorem actualOldRatioUsedAmbientRestrict432(p:(U→ℝ)×(V→ℝ)):
    actualOldRatioUsedObserverRestrict432 Used (actualOldRatioUsedAmbientSplit432 Used p)=p.1:=by
  funext i
  unfold actualOldRatioUsedObserverRestrict432 actualOldRatioUsedAmbientSplit432
  have he: (actualUsedUnusedEquiv Used)(Sum.inl i)=i.val:=rfl
  rw [←he,Equiv.symm_apply_apply]
  rfl

theorem actualOldRatioUsedAmbientDensityMarginal432(x:U→ℝ):
    (∫u:V→ℝ,actualComplexDensity Q β
      (actualOldRatioUsedAmbientSplit432 Used (x,u)))=
      actualComplexDensity QU β x:=by
  unfold actualOldRatioUsedAmbientSplit432
  simp_rw [actualOldDensityScale432]
  unfold actualHeldLocalPrecision
  rw [actualOldDensityScale432]
  have hb:0<(β*(y⁻¹:ℝ)).re:=by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos hβ (inv_pos.2 hy)
  exact actualUsedMarginalFromFullWindows w rows Used hCov _ hb x

variable (F:(U→ℝ)→ℂ)
variable (hMP:MeasurePreserving (actualOldRatioUsedAmbientSplit432 Used)
  ((volume:Measure (U→ℝ)).prod (volume:Measure (V→ℝ))) (volume:Measure (I→ℝ)))
variable (hInt:Integrable
  (fun p:(U→ℝ)×(V→ℝ)=>F p.1*actualComplexDensity Q β
    (actualOldRatioUsedAmbientSplit432 Used p))
  ((volume:Measure (U→ℝ)).prod (volume:Measure (V→ℝ))))

/-- Original true full physical density, same selected chart;
pullback the entire observer before the integral over unused
coordinates, keeping selected ratio factors inside F. -/
theorem actualOldRatioFullAmbientObserverIntegral432:
    (∫z:I→ℝ,F(actualOldRatioUsedObserverRestrict432 Used z)*actualComplexDensity Q β z)=
      ∫x:U→ℝ,F x*actualComplexDensity QU β x:=by
  have hFun:
      (fun z:I→ℝ=>F(actualOldRatioUsedObserverRestrict432 Used z)*actualComplexDensity Q β z)
        ∘ actualOldRatioUsedAmbientSplit432 Used=
        (fun p:(U→ℝ)×(V→ℝ)=>F p.1*actualComplexDensity Q β
          (actualOldRatioUsedAmbientSplit432 Used p)):=by
    funext p
    simp [Function.comp_apply,actualOldRatioUsedAmbientRestrict432]
  calc
    _=(∫p:(U→ℝ)×(V→ℝ),F p.1*actualComplexDensity Q β
      (actualOldRatioUsedAmbientSplit432 Used p)
        ∂ ((volume:Measure (U→ℝ)).prod (volume:Measure (V→ℝ)))):=by
      rw [←hFun]
      exact (hMP.integral_comp _).symm
    _=∫x:U→ℝ,∫u:V→ℝ,F x*actualComplexDensity Q β
      (actualOldRatioUsedAmbientSplit432 Used (x,u)):=integral_prod _ hInt
    _=_:=by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul,actualOldRatioUsedAmbientDensityMarginal432 w rows Used y β hy hβ hCov]

end
end Step17Source.Occupied.Marked
