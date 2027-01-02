import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Original compact plateaux for a FRESH stage, chosen before
physical fitting. Exact original admissible profile shape,
normalization and widths unchanged. Do not replace an already
selected history's profile by this new choice. Source-only
candidate using the tracked mathlib smooth transition theorem. -/
namespace Step17Source.Occupied.Marked
noncomputable section

/-- Original chi=1 on (-∞,1], chi=0 on [4,∞). This is one
literal real smooth profile, available for auxiliary compact clip,
broad/hard, rare, interior, and frozen-log use before fit. -/
def actualFreshSmoothPlateauJan02(x:ℝ):ℝ:=
  Real.smoothTransition ((4-x)/3)

theorem actualFreshSmoothPlateauRangeJan02(x:ℝ):
    0≤actualFreshSmoothPlateauJan02 x∧actualFreshSmoothPlateauJan02 x≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actualFreshSmoothPlateauOneJan02(x:ℝ)(h:x≤1):
    actualFreshSmoothPlateauJan02 x=1:=by
  unfold actualFreshSmoothPlateauJan02
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem actualFreshSmoothPlateauZeroJan02(x:ℝ)(h:4≤x):
    actualFreshSmoothPlateauJan02 x=0:=by
  unfold actualFreshSmoothPlateauJan02
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem actualFreshSmoothPlateauContDiffJan02:ContDiff ℝ ⊤ actualFreshSmoothPlateauJan02:=by
  unfold actualFreshSmoothPlateauJan02
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem actualFreshSmoothPlateauSixJan02:ContDiff ℝ 6 actualFreshSmoothPlateauJan02:=
  actualFreshSmoothPlateauContDiffJan02.of_le (by simp)

/-- Actual whole radius profile, with literal original scale
width (not a new fitted physical variable). For rho choose its
original larger compact width; for chi_hold choose a wider
margin before fit, in which every actual existing hard protector
support is contained. The squared argument is smooth at zero. -/
def actualFreshSmoothRadiusProfileJan02(w r:ℝ):ℝ:=
  actualFreshSmoothPlateauJan02 ((r/w)^2)

theorem actualFreshSmoothRadiusRangeJan02(w r:ℝ):
    0≤actualFreshSmoothRadiusProfileJan02 w r∧actualFreshSmoothRadiusProfileJan02 w r≤1:=
  actualFreshSmoothPlateauRangeJan02 _

theorem actualFreshSmoothRadiusContDiffJan02(w:ℝ):
    ContDiff ℝ ⊤ (actualFreshSmoothRadiusProfileJan02 w):=by
  unfold actualFreshSmoothRadiusProfileJan02
  exact actualFreshSmoothPlateauContDiffJan02.comp (by fun_prop)

theorem actualFreshSmoothRadiusOneJan02(w r:ℝ)(hw:0<w)(hr:|r|≤w):
    actualFreshSmoothRadiusProfileJan02 w r=1:=by
  apply actualFreshSmoothPlateauOneJan02
  rw [div_pow,←sq_abs r]
  exact (div_le_iff₀ (sq_pos_of_pos hw)).mpr (by
    nlinarith [abs_nonneg r,mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hw.le (abs_nonneg r))])

theorem actualFreshSmoothRadiusZeroJan02(w r:ℝ)(hw:0<w)(hr:2*w≤|r|):
    actualFreshSmoothRadiusProfileJan02 w r=0:=by
  apply actualFreshSmoothPlateauZeroJan02
  rw [div_pow,←sq_abs r]
  apply (le_div_iff₀ (sq_pos_of_pos hw)).mpr
  nlinarith [abs_nonneg r,mul_nonneg (sub_nonneg.mpr hr) (add_nonneg (by positivity:0≤2*w) (abs_nonneg r))]

/-- Necessary fresh analytic-stage receipt. Existing value-only
repair cap merely assumes 0≤chi≤1; fixed derivatives require
these ORIGINAL additional properties. This is a constructor
for one allowed prefit choice, not an assumed analytic callback. -/
structure ActualFreshSmoothProfileReceiptJan02 (χ:ℝ→ℝ):Prop where
  range:∀x,0≤χ x∧χ x≤1
  one:∀x,x≤1→χ x=1
  zero:∀x,4≤x→χ x=0
  smooth:ContDiff ℝ ⊤ χ

theorem actualFreshSmoothProfileReceiptJan02:
    ActualFreshSmoothProfileReceiptJan02 actualFreshSmoothPlateauJan02:=
  ⟨actualFreshSmoothPlateauRangeJan02,actualFreshSmoothPlateauOneJan02,
    actualFreshSmoothPlateauZeroJan02,actualFreshSmoothPlateauContDiffJan02⟩

end
end Step17Source.Occupied.Marked
