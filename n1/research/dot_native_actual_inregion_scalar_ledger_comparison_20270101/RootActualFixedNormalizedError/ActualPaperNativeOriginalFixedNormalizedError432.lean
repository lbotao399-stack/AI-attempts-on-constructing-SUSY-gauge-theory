import ActualPaperNativeOriginalScalarLedgerFloor432

/-! Fixed observing scale comparison of two original compensated
marked readings. The numerator, denominator and both normalizations
are literal original GramM objects, with their own scalar resets.
The actual fitted-trajectory error on the complete two readings is an
explicit input. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

/-- The finite global normalized error from one denominator floor,
not an extra assumption on the second normalized law. -/
theorem actualPaperNativeOriginalRatioError432
    (P Q D E:ℂ)(d δ M:ℝ)(hd:0<d)(hδ:0≤δ)(hM:0≤M)
    (hD:d≤‖D‖)(hE:‖D-E‖≤δ)(hP:‖P-Q‖≤δ)(hQ:‖Q‖≤M)(he:δ≤d/2):
    ‖P/D-Q/E‖≤(1/d+2*M/d^2)*δ:=by
  have hElow:d/2≤‖E‖:=by
    have ht:‖D‖≤‖D-E‖+‖E‖:=by
      have h:=norm_add_le (D-E) E
      simpa only [sub_add_cancel] using h
    linarith
  have hDn:D≠0:=by
    intro h
    rw [h,norm_zero] at hD
    linarith
  have hEn:E≠0:=by
    intro h
    rw [h,norm_zero] at hElow
    linarith
  have hde:0<‖D‖:=lt_of_lt_of_le hd hD
  have hee:0<‖E‖:=lt_of_lt_of_le (by positivity) hElow
  have hx:P/D-Q/E=(P-Q)/D+Q*(E-D)/(D*E):=by
    field_simp
    <;> ring
  rw [hx]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_sub_rev E D]
  have h1:‖P-Q‖/‖D‖≤δ/d:=
    div_le_div₀ hδ hP hd hD
  have h2:‖Q‖*‖D-E‖/(‖D‖*‖E‖)≤(M*δ)/(d*(d/2)):=by
    apply div_le_div₀ (mul_nonneg hM hδ) (mul_le_mul hQ hE (norm_nonneg _) hM) (by positivity)
    exact mul_le_mul hD hElow (by positivity) (norm_nonneg _)
  apply (add_le_add h1 h2).trans
  apply le_of_eq
  field_simp
  <;> ring

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B
def actualPaperNativeOriginalCompensatedMarked432(R:GramM N)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ):ℂ:=
  actualPaperNativeOriginalLinearMarked432 (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A f

theorem actualPaperNativeOriginalCompensatedNormalizedError432
    (R S:GramM N)(P:Grasp Y B e)(A A':Loom N)(f g:Orbit N→Phys N→L[ℂ]ℂ)
    (d δ M:ℝ)(hd:0<d)(hδ:0≤δ)(hM:0≤M)
    (hD:d≤‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A‖)
    (hE:‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A-
      partitionZ (actualPaperNativeOriginalScalarReset432 S (-S.v)) P A'‖≤δ)
    (hP:‖actualPaperNativeOriginalCompensatedMarked432 R P A f-
        actualPaperNativeOriginalCompensatedMarked432 S P A' g‖≤δ)
    (hQ:‖actualPaperNativeOriginalCompensatedMarked432 S P A' g‖≤M)(he:δ≤d/2):
    ‖actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A-
      actualPaperNativeOriginalLinearMarked432 S P A' g/partitionZ S P A'‖≤(1/d+2*M/d^2)*δ:=by
  rw [←actualPaperNativeOriginalResetRatio432 R (-R.v) P A f,
    ←actualPaperNativeOriginalResetRatio432 S (-S.v) P A' g]
  exact actualPaperNativeOriginalRatioError432
    (actualPaperNativeOriginalCompensatedMarked432 R P A f)
    (actualPaperNativeOriginalCompensatedMarked432 S P A' g)
    (partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A)
    (partitionZ (actualPaperNativeOriginalScalarReset432 S (-S.v)) P A') d δ M hd hδ hM hD hE hP hQ he

end
end Paper
#print axioms Paper.actualPaperNativeOriginalRatioError432
#print axioms Paper.actualPaperNativeOriginalCompensatedNormalizedError432
