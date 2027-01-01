import ActualEllContourCompactNonzero432
import Mathlib.Analysis.Matrix.Spectrum

/-! Literal actual original chosen positive square-root interval
implies nonsingularity of the actual fixed circular contour at
every real momentum in the physical compact box. Actual row
constants are not arbitrary; they carry the physical spectral
choice from original §8.6. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix ComplexOrder

def actualEllModifiedDifference432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualModifiedH (actualDiagonalHistory steps) row.σfine p-(row.cdfine:ℂ) • 1

/-- Exact original actual real spectral choice for the current
positive ell contour. Bounds refer to the literal actual matrix,
not an unrelated Hermitian family or arbitrary native row. -/
structure ActualEllStageRootInterval432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Prop where
  lowerPos:0<row.fineRoot.lower
  lowerUpper:row.fineRoot.lower≤row.fineRoot.upper
  spectral:∀p∈actualHistoryRealCompact432 (3*Real.pi/2),
    ∀z∈spectrum ℂ (actualEllModifiedDifference432 steps row p),
      ∃x:ℝ,row.fineRoot.lower≤x ∧ x≤row.fineRoot.upper ∧ z=(x:ℂ)

theorem actualEllContourDistance432 (row:ActualOrdinaryRowConstants)
    (hM:0≤row.fineRoot.upper)(t:ℝ):
    ‖actualEllContourPoint432 row t-(((row.fineRoot.lower+row.fineRoot.upper)/2:ℝ):ℂ)‖=
      row.fineRoot.upper/2:=by
  unfold actualEllContourPoint432
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hM (by norm_num)),Complex.norm_exp]
  have hphase:(((2*Real.pi:ℂ)*Complex.I*(t:ℂ))).re=0:=by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hphase,Real.exp_zero,mul_one]

theorem actualEllContourAvoidsSpectrum432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualEllStageRootInterval432 steps row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2))(t:ℝ):
    actualEllContourPoint432 row t∉spectrum ℂ (actualEllModifiedDifference432 steps row p):=by
  intro hz
  obtain ⟨x,hx,hx',he⟩:=h.spectral p hp _ hz
  have hd:=actualEllContourDistance432 row (h.lowerPos.le.trans h.lowerUpper) t
  rw [he,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hd
  have hbound:|x-(row.fineRoot.lower+row.fineRoot.upper)/2|≤
      (row.fineRoot.upper-row.fineRoot.lower)/2:=by
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [h.lowerPos]

/-- Exact actual determinant-safe contour from physical spectral
choice. This rebinding can feed compact complex strip source. -/
theorem actualEllRealContourDetFromSpectral432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualEllStageRootInterval432 steps row):
    ActualEllRealContourDetSafe432 steps row:=by
  intro p hp t ht
  have hz:=actualEllContourAvoidsSpectrum432 steps row h p hp t
  have hUnit:IsUnit (actualEllContourMatrix432 steps row p t):=by
    unfold actualEllContourMatrix432
    have hE : IsUnit (algebraMap ℂ (Matrix HistTwo HistTwo ℂ) (actualEllContourPoint432 row t)-actualEllModifiedDifference432 steps row p) := (spectrum.mem_resolventSet_iff).mp (by simpa [spectrum] using hz)
    simpa [actualEllModifiedDifference432, Algebra.algebraMap_eq_smul_one] using hE
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllRealContourDetFromSpectral432
