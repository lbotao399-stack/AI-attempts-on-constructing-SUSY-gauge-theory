import LocalProbability

/-!
# The last field held fixed with the original non-normalized history measure
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable {H : Paths n m} [MeasurableSpace H.past] {Z : Chain n m}

def historyLaw.atPoint (a : historyLaw H) (V : Config m) :=
  a.ref.withDensity (fun u => a.weight (V,u))

theorem historyLaw.held (a : historyLaw H) (V : Config m) (f : H.past → ℝ≥0∞)
    (p : Measurable f) : H.take V f = ∫⁻ u, f u ∂a.atPoint V := by
  rw [a.eval V f p,atPoint,lintegral_withDensity_eq_lintegral_mul _ _ p]
  · rfl
  exact a.meas.comp (measurable_const.prodMk measurable_id)

theorem historyLaw.volume (a : historyLaw H) (V : Config m) (q : H.matchesChain Z) :
    (a.atPoint V) Set.univ = ENNReal.ofReal (Z.out (fun _ => 1) V) := by
  have t := q (fun _ => 1) measurable_const (integrable_const _) (fun _ => zero_le_one) V
  rw [a.held _ _ measurable_const] at t
  simpa using t

theorem historyLaw.finite_at (a : historyLaw H) (V : Config m) (q : H.matchesChain Z) :
    IsFiniteMeasure (a.atPoint V) := by
  constructor
  rw [a.volume V q]
  exact ENNReal.ofReal_lt_top

theorem historyLaw.real_at (a : historyLaw H) (V : Config m) (q : H.matchesChain Z) :
    (a.atPoint V).real Set.univ = Z.out (fun _ => 1) V := by
  rw [measureReal_def,a.volume V q,ENNReal.toReal_ofReal (chain_positive Z _ (fun _ => zero_le_one) V)]

theorem historyLaw.scalar (a : historyLaw H) (V : Config m) (q : H.matchesChain Z)
    (f : Config n → ℝ) (p : Measurable f) (u : Integrable f (linkMeasure n))
    (g : ∀ W, 0 ≤ f W) :
    Integrable (fun z => f (H.source V z)) (a.atPoint V) ∧
    ∫ z, f (H.source V z) ∂a.atPoint V = Z.out f V := by
  have m : Measurable (fun z => f (H.source V z)) :=
    p.comp (a.source.comp (measurable_const.prodMk measurable_id))
  have t := q f p u g V
  rw [a.held _ _ m.ennreal_ofReal] at t
  have h : Integrable (fun z => f (H.source V z)) (a.atPoint V) := by
    refine ⟨m.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => g (H.source V z)),t]
    exact ENNReal.ofReal_lt_top
  refine ⟨h,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun z => g (H.source V z))] at t
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => g _)
    (chain_positive Z f g V)).mp t

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.historyLaw.held
#print axioms XuGap.MagneticGrid.Centered.historyLaw.volume
#print axioms XuGap.MagneticGrid.Centered.historyLaw.finite_at
#print axioms XuGap.MagneticGrid.Centered.historyLaw.real_at
#print axioms XuGap.MagneticGrid.Centered.historyLaw.scalar

/-!
# Exact recovery of a complex integral from shifted real tests
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

theorem undo_shift {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (x : ℝ) (f : α → ℝ) (m : Measurable f) (t : ℝ) (u : ∀ z, ‖f z‖ ≤ t)
    (h : ∀ b : ℝ, ENNReal.ofReal (x + b * μ.real Set.univ) ≤
      ∫⁻ z, ENNReal.ofReal (f z+b) ∂μ) :
    x ≤ ∫ z, f z ∂μ := by
  have a := (integrable_const (μ:=μ) t).mono' m.aestronglyMeasurable (Eventually.of_forall u)
  have q (z : α) : 0 ≤ f z + t := by
    have l : -f z ≤ t := (neg_le_abs (f z)).trans (u z)
    linarith only [l]
  have p := h t
  have v : Integrable (fun z => f z+t) μ := a.add (integrable_const t)
  rw [←ofReal_integral_eq_lintegral_ofReal v (Eventually.of_forall q)] at p
  have b := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg q)).mp p
  rw [integral_add a (integrable_const t),integral_const,smul_eq_mul,mul_comm _ t] at b
  exact le_of_add_le_add_right b

theorem all_phases {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (x : ℂ) (f : α → ℂ) (m : Measurable f) (t : ℝ) (u : ∀ z, ‖f z‖ ≤ t)
    (h : ∀ (c : ℂ) (b : ℝ), ENNReal.ofReal ((c*x).re + b * μ.real Set.univ) ≤
      ∫⁻ z, ENNReal.ofReal ((c*f z).re+b) ∂μ) :
    x = ∫ z, f z ∂μ := by
  have a := (integrable_const (μ:=μ) t).mono' m.aestronglyMeasurable (Eventually.of_forall u)
  have l (c : ℂ) : (c*x).re ≤ (c * ∫ z, f z ∂μ).re := by
    rw [←integral_const_mul]
    refine le_trans (b:=∫ z, (c*f z).re ∂μ) ?_ (le_of_eq (integral_re (a.const_mul c)))
    exact undo_shift μ _ _ (Complex.measurable_re.comp (measurable_const.mul m))
      (‖c‖*t) (fun z => (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u _) (norm_nonneg _))) (h c)
  let d := x - ∫ z, f z ∂μ
  have e : (conj d * d).re ≤ 0 := by
    conv_lhs => rhs; unfold d
    rw [mul_sub,Complex.sub_re]
    exact sub_nonpos.mpr (l _)
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg d)))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.undo_shift
#print axioms XuGap.MagneticGrid.Centered.all_phases
