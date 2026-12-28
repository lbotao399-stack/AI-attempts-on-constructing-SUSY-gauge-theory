import BareLaw

/-!
# Positive intermediate likelihoods and full Fubini before taking any limit
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Bond (n m : ℕ) where
  read : Config n → Config m → ℝ
  meas : Measurable (Function.uncurry read)
  pos : ∀ U V, 0 ≤ read U V
  unit : ∀ U, ∫ V, read U V ∂linkMeasure m = 1

variable (w : Bond n m) {f : Config n → ℝ}

def Bond.out (w : Bond n m) (f : Config n → ℝ) (V : Config m) :=
  ∫ U, f U * w.read U V ∂linkMeasure n

theorem bond_meas (U : Config n) : Measurable (w.read U) :=
  w.meas.comp (measurable_const.prodMk measurable_id)

theorem bond_integrable (U : Config n) : Integrable (w.read U) (linkMeasure m) := by
  by_contra h
  have a := w.unit U
  rw [integral_undef h] at a
  exact zero_ne_one a

theorem joint_integrable (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    Integrable (Function.uncurry fun U V => f U * w.read U V)
      ((linkMeasure n).prod (linkMeasure m)) := by
  apply (integrable_prod_iff ((h.comp measurable_fst).mul w.meas).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun U => (bond_integrable w U).const_mul (f U),?_⟩
  have e (U : Config n) :
      (∫ V, ‖f U * w.read U V‖ ∂linkMeasure m) = ‖f U‖ := by
    simp_rw [norm_mul,Real.norm_eq_abs (w.read U _),abs_of_nonneg (w.pos U _)]
    rw [integral_const_mul,w.unit,mul_one]
  change Integrable (fun U => ∫ V, ‖f U * w.read U V‖ ∂linkMeasure m) (linkMeasure n)
  simp_rw [e]
  exact i.norm

theorem out_meas (h : Measurable f) : Measurable (w.out f) :=
  (((h.comp measurable_fst).mul w.meas).stronglyMeasurable.integral_prod_left
    (μ:=linkMeasure n)).measurable

theorem out_pos (h : ∀ U, 0 ≤ f U) (V : Config m) : 0 ≤ w.out f V :=
  integral_nonneg fun U => mul_nonneg (h U) (w.pos U V)

theorem out_integrable (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    Integrable (w.out f) (linkMeasure m) := (joint_integrable w h i).integral_prod_right

theorem out_mass (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    (∫ V, w.out f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  unfold Bond.out
  rw [←integral_integral_swap (joint_integrable w h i)]
  simp_rw [integral_const_mul,w.unit,mul_one]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bond_meas
#print axioms XuGap.MagneticGrid.bond_integrable
#print axioms XuGap.MagneticGrid.joint_integrable
#print axioms XuGap.MagneticGrid.out_meas
#print axioms XuGap.MagneticGrid.out_pos
#print axioms XuGap.MagneticGrid.out_integrable
#print axioms XuGap.MagneticGrid.out_mass
