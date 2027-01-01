import B7ActualOldBareEntirePhysicalDenominator432
import LatticeGap.Xi.Ensemble

/-! Literal actual old P bare denominator analytic family on one
independent original period. The plaquettes are actual lifted cover
at embed x exactly once; Pf/berezin uses actual P. Source-only. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def magneticFaceTrace (U:Config n):ℝ :=
  ∑ x:Site n, ∑ μ:Fin 4, ∑ ν:Fin 4,
    if μ<ν then traceReal (plaquette (LatticeGap.Magnetic.lift U)
      (LatticeGap.Magnetic.embed x) μ ν)/2 else 0

def magneticFaceCollar (U:Config n):ℝ :=
  ∏ x:Site n, ∏ μ:Fin 4, ∏ ν:Fin 4,
    if μ<ν then collar (plaquette (LatticeGap.Magnetic.lift U)
      (LatticeGap.Magnetic.embed x) μ ν) else 1

def bareEntireP (z:ℂ):ℂ :=
  ∫ U:Config n,Complex.exp (z*(magneticFaceTrace U:ℂ))*
    (magneticFaceCollar U:ℂ)*LatticeGap.Magnetic.berezin U 0 1 ∂linkMeasure n

theorem real_magnetic_gauge_factor (β:ℝ)(U:Config n):
    LatticeGap.Magnetic.gaugeDensity β U=
      Real.exp (β*magneticFaceTrace U)*magneticFaceCollar U:=by
  classical
  unfold LatticeGap.Magnetic.gaugeDensity magneticFaceTrace magneticFaceCollar
  simp only [Finset.mul_sum,Real.exp_sum]
  simp only [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro μ hμ
  apply Finset.prod_congr rfl
  intro ν hν
  by_cases h:μ<ν
  · simp [h,plaquetteWeight]
    congr 2
    ring
  · simp [h]

theorem bareEntireP_real (β:ℝ):
    bareEntireP (n:=n) β=LatticeGap.Magnetic.vacuum n β 0:=by
  unfold bareEntireP LatticeGap.Magnetic.vacuum LatticeGap.Magnetic.integral
  apply integral_congr_ae
  filter_upwards [] with U
  rw [real_magnetic_gauge_factor]
  push_cast
  rw [Complex.ofReal_exp]

end B7ActualOldBarePartition
