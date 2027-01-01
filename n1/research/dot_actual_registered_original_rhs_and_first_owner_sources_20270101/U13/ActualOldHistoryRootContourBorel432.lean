import ActualOldHistoryHeldFromRHSLiteral432
import ActualOldHistoryCompressionBorelAssembly432
import ActualOldHistoryPhysicalStationaryBorel432

/-! Literal old current rooted scalar contour Borel. Use the
same actual countable compression family on the joint held
parameter×original contour time. Trace is of ONE whole
physical color-block path, not a cyclic global trace. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]
variable (lo hi:ℝ)

theorem actualOldHistoryContourPointBorel432:
    Measurable(fun z:Z×ℝ=>actualCompressionContourPoint lo hi z.2):=by
  unfold actualCompressionContourPoint
  fun_prop

/-- For the literal joint certificate this is exactly the
original negative-half rooted log path integrand. Its fixed
label is transported from actual contour0 by the recursive
physical iso, retaining all read and weight membership. -/
def actualOldHistoryRootLogBorelCoeff432
    (A:ActualOldFixedPathBorel432 (Z×ℝ) (SpinCompression N M) (SpinCompression N M) Read)
    (i:SpinCompression N M)(p:A.Path i i)(z:Z):ℂ:=
  -(1/2:ℂ)*∫t in (0:ℝ)..1,
    Complex.log (actualCompressionContourPoint lo hi t)*
      Matrix.trace (A.coeff (z,t) i i p)*actualCompressionContourSpeed hi t

theorem actualOldHistoryRootLogBorelCoeff_measurable432
    (A:ActualOldFixedPathBorel432 (Z×ℝ) (SpinCompression N M) (SpinCompression N M) Read)
    (i:SpinCompression N M)(p:A.Path i i):
    Measurable(actualOldHistoryRootLogBorelCoeff432 lo hi A i p):=by
  unfold actualOldHistoryRootLogBorelCoeff432
  apply measurable_const.mul
  have hTrace:Measurable(fun z:Z×ℝ=>Matrix.trace (A.coeff z i i p)):=by
    unfold Matrix.trace
    exact Finset.measurable_sum _ (fun c _=>A.measurableCoeff i i p c c)
  have hz:=actualOldHistoryContourPointBorel432 (Z:=Z) lo hi
  have hs:Measurable(fun z:Z×ℝ=>actualCompressionContourSpeed hi z.2):=by
    unfold actualCompressionContourSpeed
    fun_prop
  have hJoint:=((Complex.measurable_log.comp hz).mul hTrace).mul hs
  rw [show ∀z:Z,(∫t in (0:ℝ)..1,Complex.log (actualCompressionContourPoint lo hi t)*
      Matrix.trace (A.coeff (z,t) i i p)*actualCompressionContourSpeed hi t)=
      ∫t in Set.Ioc (0:ℝ) 1, Complex.log (actualCompressionContourPoint lo hi t)*
        Matrix.trace (A.coeff (z,t) i i p)*actualCompressionContourSpeed hi t from by
        intro z; exact intervalIntegral.integral_of_le (by norm_num)]
  exact hJoint.integral_prod_right

theorem actualOldHistoryRootLogBorelDifference_measurable432
    (A B:ActualOldFixedPathBorel432 (Z×ℝ) (SpinCompression N M) (SpinCompression N M) Read)
    (i:SpinCompression N M)(shape:A.Path i i≃B.Path i i)(p:A.Path i i):
    Measurable(fun z=>actualOldHistoryRootLogBorelCoeff432 lo hi A i p z-
      actualOldHistoryRootLogBorelCoeff432 lo hi B i (shape p) z):=
  (actualOldHistoryRootLogBorelCoeff_measurable432 lo hi A i p).sub
    (actualOldHistoryRootLogBorelCoeff_measurable432 lo hi B i (shape p))

/-- Direct equality receipt comparing the genuine native
root contour path on each held chart with the constructed
fixed joint coefficient. The pathwise equality below uses
the explicit original structural ζ shape, not the summed
resolvent. Original actual strip and complete reads remain. -/
theorem actualOldHistoryRootLogBorelOriginal432
    (A:ActualOldFixedPathBorel432 (Z×ℝ) (SpinCompression N M) (SpinCompression N M) Read)
    (B:Z→ActualRootContourPathFamily (SpinCompression N M) Read)
    (i:SpinCompression N M)(p:A.Path i i)
    (q:∀z,(B z).bank 0 |>.Path i i)
    (h:∀z t,let ζ:=actualCompressionContourPoint lo hi t
      A.coeff (z,t) i i p=((B z).bank ζ).coeff i i ((B z).sameShape ζ i i (q z))):
    Measurable(fun z=>actualRootLogPathCoeff (B z) lo hi i (q z)):=by
  have he:∀z,actualRootLogPathCoeff (B z) lo hi i (q z)=
      actualOldHistoryRootLogBorelCoeff432 lo hi A i p z:=by
    intro z
    unfold actualRootLogPathCoeff actualOldHistoryRootLogBorelCoeff432
    simp_rw [h]
  simp_rw [he]
  exact actualOldHistoryRootLogBorelCoeff_measurable432 lo hi A i p

end Step17Source.Occupied.Marked
