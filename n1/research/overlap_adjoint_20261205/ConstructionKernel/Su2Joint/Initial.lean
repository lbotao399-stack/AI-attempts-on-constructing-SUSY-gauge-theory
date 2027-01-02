import Su2Joint.Collar
import Su2Joint.Image
import Su2Iteration.Regular
import Su2Construction.DressOperator

/-! The complete physical density relative to the stationary Gaussian. A continuous representative for the bare overlap is needed only on the nonzero gauge support. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU1GaugeContinuityU01

theorem observable_factors (A : Config n → Op n) (h : Continuous A) (L : List (Slot n)) :
    Observable n (Slot n) (fun U => factors (A U) L) := by
  induction L with
  | nil => exact .const 1
  | cons i L ih =>
    simp only [factors,List.map_cons,List.prod_cons]
    exact ((Observable.const 1).add (.mulScalar (bounded_continuous continuous_const)
      ((Observable.const (gen (Pi.single i 1))).product
      (observable_gen _ ((continuous_apply i).comp h))))).product ih

variable (r : FixedRegulator) (m : ℝ)

def initial (U : r.gaugeConfig) : Bra r.slots :=
  ((gaugeDensity r.beta U:ℂ) * (2:ℂ)^(6*r.geometry.n^4)) • weight (difference U m)

theorem initial_observable : Observable r.geometry.n r.slots (initial r m) := by
  obtain ⟨A,h,hA⟩ := overlap_representative (n:=r.geometry.n) r.beta
  let B : r.gaugeConfig → Op r.geometry.n :=
    fun U => charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • A U) - (2:ℂ) • charge
  have hb : Continuous B := (continuous_const.mul (continuous_const.add
    (continuous_const.smul h))).sub continuous_const
  have he : initial r m = fun U => ((gaugeDensity r.beta U:ℂ) * (2:ℂ)^(6*r.geometry.n^4)) •
      weight (B U) := by
    funext U
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [initial,hu]
    simp only [initial,B,hA U hu,difference,majoranaMatrix,massive]
  rw [he]
  exact Observable.mulScalar (bounded_continuous
    ((Complex.continuous_ofReal.comp (gaugeDensity_continuous _)).mul continuous_const)) (observable_factors B hb _)

def actual : Relative r.geometry.n := ⟨initial r m,initial_observable r m⟩

theorem exact_read (U : r.gaugeConfig) (p : Bra r.slots) :
    (actual r m).physical.read U p = (gaugeDensity r.beta U:ℂ) * fieldKet U m p := by
  change reference r.geometry.n (p * initial r m U) = _
  rw [initial,mul_smul_comm,map_smul,smul_eq_mul,mul_assoc,← weighted_read]
  by_cases hu : gaugeDensity r.beta U = 0
  · simp only [hu,Complex.ofReal_zero,zero_mul]
  rw [original r.geometry.even hu]

theorem actual_physical :
    (actual r m).physical = microscopic r m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩ := by
  apply separated
  intro U k f
  rw [exact_read,microscopic_read,Pi.one_apply,mul_one]

def multiply (D : Relative n) {P : Config n → Bra (Slot n)}
    (h : Observable n (Slot n) P) : Relative n :=
  ⟨_,h.product D.bounded⟩

theorem multiply_physical (D : Relative n) {P : Config n → Bra (Slot n)}
    (h : Observable n (Slot n) P) :
    (multiply D h).physical = mark D.physical h := by
  apply separated
  intro U k f
  exact congrArg (reference n) (mul_assoc (blade f) (P U) (D.value U)).symm

theorem multiply_cost (D : Relative n) {P : Config n → Bra (Slot n)}
    (h : Observable n (Slot n) P) :
    (multiply D h).cost ≤ uniform (spinSize (Slot n) (h:=2) (by norm_num)) P * D.cost :=
  uniform_mul _ h D.bounded

end XuGap.Su2Construction.Joint
end
