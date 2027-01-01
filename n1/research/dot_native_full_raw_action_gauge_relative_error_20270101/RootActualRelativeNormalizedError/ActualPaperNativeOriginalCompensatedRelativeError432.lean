import ActualPaperNativeOriginalFixedNormalizedError432

/-! Relative normalization comparison: if the actual fitted complete marked and unmarked differences are priced relative to the same compensated partition, the observing pressure floor cancels from the numerical error constant. Actual relative source bounds remain explicit. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPaperNativeOriginalRelativeRatioError432
    (P Q D E:ℂ)(ε M:ℝ)(hε:0≤ε)(hM:0≤M)(hsmall:ε≤1/2)(hD:D≠0)
    (hE:‖D-E‖≤ε*‖D‖)(hP:‖P-Q‖≤ε*‖D‖)(hQ:‖Q‖≤M*‖D‖):
    ‖P/D-Q/E‖≤(1+2*M)*ε:=by
  have hDn:0<‖D‖:=norm_pos_iff.mpr hD
  have hsum:‖D‖≤‖D-E‖+‖E‖:=by
    simpa only [sub_add_cancel] using norm_add_le (D-E) E
  have hElow:‖D‖/2≤‖E‖:=by
    have hhalf:=mul_le_mul_of_nonneg_right hsmall hDn.le
    linarith
  have hEn:0<‖E‖:=lt_of_lt_of_le (by positivity) hElow
  have hE0:E≠0:=norm_pos_iff.mp hEn
  have hsplit:P/D-Q/E=(P-Q)/D+(Q/E)*((E-D)/D):=by
    field_simp
    <;> ring
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,norm_div,norm_div,norm_sub_rev E D]
  have h1:‖P-Q‖/‖D‖≤ε:=(div_le_iff₀ hDn).2 hP
  have h2:‖D-E‖/‖D‖≤ε:=(div_le_iff₀ hDn).2 hE
  have h3:‖Q‖/‖E‖≤2*M:=by
    apply (div_le_iff₀ hEn).2
    have hh:=mul_le_mul_of_nonneg_left hElow (show 0≤2*M by positivity)
    nlinarith [hQ,hh]
  have h4:=mul_le_mul h3 h2 (div_nonneg (norm_nonneg _) hDn.le) (show 0≤2*M by positivity)
  exact (add_le_add h1 h4).trans (le_of_eq (by ring))

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N"=>CSide m B
theorem actualPaperNativeOriginalCompensatedRelativeError432
    (R S:GramM N)(P:Grasp Y B e)(A A':Loom N)(f g:Orbit N→Phys N→L[ℂ]ℂ)
    (ε M:ℝ)(hε:0≤ε)(hM:0≤M)(hsmall:ε≤1/2)
    (hD:partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A≠0)
    (hE:‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A-
      partitionZ (actualPaperNativeOriginalScalarReset432 S (-S.v)) P A'‖≤
      ε*‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A‖)
    (hP:‖actualPaperNativeOriginalCompensatedMarked432 R P A f-
      actualPaperNativeOriginalCompensatedMarked432 S P A' g‖≤
      ε*‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A‖)
    (hQ:‖actualPaperNativeOriginalCompensatedMarked432 S P A' g‖≤
      M*‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A‖):
    ‖actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A-
      actualPaperNativeOriginalLinearMarked432 S P A' g/partitionZ S P A'‖≤(1+2*M)*ε:=by
  rw [←actualPaperNativeOriginalResetRatio432 R (-R.v) P A f,
    ←actualPaperNativeOriginalResetRatio432 S (-S.v) P A' g]
  exact actualPaperNativeOriginalRelativeRatioError432 _ _ _ _ ε M hε hM hsmall hD hE hP hQ

end
end Paper
#print axioms Paper.actualPaperNativeOriginalRelativeRatioError432
#print axioms Paper.actualPaperNativeOriginalCompensatedRelativeError432
