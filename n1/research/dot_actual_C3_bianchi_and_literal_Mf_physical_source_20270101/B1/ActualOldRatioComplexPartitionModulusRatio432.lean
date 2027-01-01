import ActualOldRatioComplexDensityAbsFactor432

/-! Actual original complex partition modulus prefactor of
the same normalized density. The scalar principal half-power
norm identity is explicit; no physical covariance assumption
is added. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (Q:Matrix I I ℝ)(β:ℂ)(hQ:Q.PosDef)(hβ:0<β.re)

/-- The exact scalar half-power identity follows from
principal cpow at real exponent 1/2: |z^r|=|z|^r for
z nonzero and r real. No branch phase assumption. -/
variable (hHalf:∀b:ℂ,0<b.re→
    ‖((Real.pi:ℂ)/(b/2))^(1/2:ℂ)‖=Real.sqrt (2*Real.pi/‖b‖))

theorem actualOldRatioComplexPartitionModulusRatio432:
    ‖originalComplexPartition944 Q (β.re:ℂ)‖/
      ‖originalComplexPartition944 Q β‖=
      (Real.sqrt (‖β‖/β.re))^(Fintype.card I):=by
  have hr:0<((β.re:ℂ)).re:=by simpa
  rw [actualComplexPartitionExact Q hQ _ hr,actualComplexPartitionExact Q hQ β hβ]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  rw [hHalf (β.re:ℂ) hr,hHalf β hβ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
  have hQ0:|((Real.sqrt Q.det)⁻¹)|≠0:=by
    exact abs_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 hQ.det_pos).ne')
  rw [mul_div_mul_left _ _ hQ0,←div_pow]
  congr 1
  have hb:0<‖β‖:=by
    apply norm_pos_iff.mpr
    intro h
    rw [h,Complex.zero_re] at hβ
    linarith
  rw [←Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hb.ne',hβ.ne',Real.pi_ne_zero]

theorem actualOldRatioComplexDensityAbsolutePhysical432(z:I→ℝ):
    ‖actualComplexDensity Q β z‖=
      (Real.sqrt (‖β‖/β.re))^(Fintype.card I)*
      ‖actualComplexDensity Q (β.re:ℂ) z‖:=by
  rw [actualOldRatioComplexDensityAbsFactor432 Q β hQ hβ z,
    actualOldRatioComplexPartitionModulusRatio432 Q β hQ hβ hHalf]

end
end Step17Source.Occupied.Marked
