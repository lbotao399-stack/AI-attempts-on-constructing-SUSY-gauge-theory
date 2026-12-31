import ActualOldLaterNextOutputBasisBankMass432
import ActualOldPriorUsedWindowConditionalReadEq432

/-! One actual reverse selected used Gaussian supplies the
NEXT common output basis price. The entire actual old next
finite assignment source is read at chart(z); the same true
single mandatory/ratio/guard/score scalar weight and
normalized physical used density multiply once. The actual
integrated scalar majorant receipt is needed; this theorem
does not manufacture it or independently sample any role. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
noncomputable section
variable {I G RR:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype RR]
variable (w:Windows I G)(A:Rows G RR)(U:Finset I)

/-- Literal actual one used normalized complex density.
The true common scalar factor includes original required
and selected roles, guards and the single actual ratio/
score. This coefficient is the output-basis read of the
actual full selected assignment source, not per-role means. -/
def actualOldNextUsedBasisIntegral432
    (y:ℝ)(β:ℂ)(weight:(U→ℝ)→ℂ)(F:(U→ℝ)→ℂ):ℂ:=
  ∫z:U→ℝ,F z*weight z*actualComplexDensity (actualHeldLocalPrecision w A U y) β z

/-- A common chart-independent output-basis price p bounds
the actual whole selected F(z) at every permissible used
chart. If the true actual one-law absolute scalar integral
is bounded by R, the NEXT integrated basis price is pR.
The two integrability receipts are actual source obligations,
not independent likelihood or density factors. -/
theorem actualOldNextUsedBasisIntegral_bound432
    (y:ℝ)(β:ℂ)(weight:(U→ℝ)→ℂ)(F:(U→ℝ)→ℂ)
    (p R:ℝ)(hp:0≤p)
    (hF:∀z,‖F z‖≤p)
    (hInt:Integrable (fun z:U→ℝ=>F z*weight z*
      actualComplexDensity (actualHeldLocalPrecision w A U y) β z))
    (hScalarInt:Integrable (fun z:U→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A U y) β z‖))
    (hR:(∫z:U→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A U y) β z‖)≤R):
    ‖actualOldNextUsedBasisIntegral432 w A U y β weight F‖≤p*R:=by
  unfold actualOldNextUsedBasisIntegral432
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫z:U→ℝ,p*(‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A U y) β z‖):=by
      apply integral_mono hInt.norm (hScalarInt.const_mul p)
      intro z
      simp only [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF z)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=p*(∫z:U→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A U y) β z‖):=integral_const_mul _ _
    _≤_:=mul_le_mul_of_nonneg_left hR hp

/-- The actual scalar integral cost is charged once to the
common next basis bank, regardless of the number of actual
output coordinates. This is the precise receiver for the
preceding actual next output basis bank mass theorem. -/
theorem actualOldNextUsedBankMass_bound432
    {Mark Out:Type}[Fintype Mark][DecidableEq Mark][Fintype Out][DecidableEq Out]
    (y:ℝ)(β:ℂ)(weight:(U→ℝ)→ℂ)
    (F:Finset Mark→Finset Out→(U→ℝ)→ℂ)
    (p:Finset Mark→Finset Out→ℝ)(r R B:ℝ)(hr:0≤r)(hR0:0≤R)
    (hp:∀I out,0≤p I out)
    (hF:∀I out z,‖F I out z‖≤p I out)
    (hInt:∀I out,Integrable (fun z:U→ℝ=>F I out z*weight z*
      actualComplexDensity (actualHeldLocalPrecision w A U y) β z))
    (hScalarInt:Integrable (fun z:U→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A U y) β z‖))
    (hR:(∫z:U→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A U y) β z‖)≤R)
    (hB:(∑I:Finset Mark,r^I.card*∑out:Finset Out,p I out)≤B):
    (∑I:Finset Mark,r^I.card*∑out:Finset Out,
      ‖actualOldNextUsedBasisIntegral432 w A U y β weight (F I out)‖)≤R*B:=by
  classical
  calc
    _≤∑I:Finset Mark,r^I.card*∑out:Finset Out,p I out*R:=by
      apply Finset.sum_le_sum
      intro I _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      apply Finset.sum_le_sum
      intro out _
      exact actualOldNextUsedBasisIntegral_bound432 w A U y β weight (F I out)
        (p I out) R (hp I out) (hF I out) (hInt I out) hScalarInt hR
    _=R*(∑I:Finset Mark,r^I.card*∑out:Finset Out,p I out):=by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro out _
      ring
    _≤_:=mul_le_mul_of_nonneg_left hB hR0

end
end Step17Source.Occupied.Marked
