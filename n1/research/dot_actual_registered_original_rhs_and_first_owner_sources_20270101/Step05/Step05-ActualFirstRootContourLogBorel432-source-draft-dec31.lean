import ActualOccupiedPhysicalGraphAndLogBanks432
import Step05ActualFirstContourFourierBorel432

/-! Original actual closed scalar path: one physical compressed root,
whole 3-color trace, actual original ζ contour and flat subtraction.
No inserted stochastic integral or independently chosen contour. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {Z I:Type*}[MeasurableSpace Z]{Read:Type}
variable (A:Z→ActualRootContourPathFamily I Read)
variable (root: I)(Path:Type)
variable (rebind:∀z,Path≃((A z).bank 0).Path root root)
variable (lo hi:ℝ)

/-- Actual original contour trace coefficient joint Borel, from the
actual fixed shape and varying spectral coefficient bank. The
original -1/2 and contour speed are retained exactly. -/
theorem actualFirstRootLogPathCoeffBorel432 (p:Path)
    (hlog:Measurable (fun t:ℝ=>Complex.log (actualCompressionContourPoint lo hi t)))
    (hCoeff:∀b c:Fin 3,Measurable (fun x:Z×ℝ=>
      let ζ:=actualCompressionContourPoint lo hi x.2
      ((A x.1).bank ζ).coeff root root ((A x.1).sameShape ζ root root (rebind x.1 p)) b c)):
    Measurable (fun z=>actualRootLogPathCoeff (A z) lo hi root (rebind z p)):=by
  have hTr:Measurable (fun x:Z×ℝ=>
      let ζ:=actualCompressionContourPoint lo hi x.2
      Matrix.trace (((A x.1).bank ζ).coeff root root
        ((A x.1).sameShape ζ root root (rebind x.1 p)))):=by
    unfold Matrix.trace Matrix.diag
    exact Finset.measurable_sum _ (fun b _=>hCoeff b b)
  have hSpeed:Measurable (fun t:ℝ=>actualCompressionContourSpeed hi t):=by
    unfold actualCompressionContourSpeed
    fun_prop
  unfold actualRootLogPathCoeff
  simp only [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
  exact measurable_const.mul (((hlog.comp measurable_snd).mul hTr).mul
    (hSpeed.comp measurable_snd)).integral_prod_right

variable (F:Z→ActualRootContourPathFamily I Read)
variable (matchPath:∀z i,((A z).bank 0).Path i i≃((F z).bank 0).Path i i)

theorem actualFirstRootLogPathDifferenceBorel432 (p:Path)
    (hlog:Measurable (fun t:ℝ=>Complex.log (actualCompressionContourPoint lo hi t)))
    (hA:∀b c:Fin 3,Measurable (fun x:Z×ℝ=>
      let ζ:=actualCompressionContourPoint lo hi x.2
      ((A x.1).bank ζ).coeff root root ((A x.1).sameShape ζ root root (rebind x.1 p)) b c))
    (hF:∀b c:Fin 3,Measurable (fun x:Z×ℝ=>
      let ζ:=actualCompressionContourPoint lo hi x.2
      ((F x.1).bank ζ).coeff root root
        ((F x.1).sameShape ζ root root (matchPath x.1 root (rebind x.1 p))) b c)):
    Measurable (fun z=>actualRootLogPathDifference (A z) (F z) (matchPath z)
      lo hi root (rebind z p)):=by
  exact (actualFirstRootLogPathCoeffBorel432 A root Path rebind lo hi p hlog hA).sub
    (actualFirstRootLogPathCoeffBorel432 F root Path (fun z=>(rebind z).trans (matchPath z root))
      lo hi p hlog hF)

end
end Step17Source.Occupied.Marked
