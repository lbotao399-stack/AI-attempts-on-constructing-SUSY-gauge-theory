import ChargeLimit.JointVariation

/-! Count the same group-coordinate pairs in two orders to compare Haar and real balls. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

namespace Volume
open Tree (Vec)
open Chart (link)
open Chart.Coordinates (log link_continuous)
variable {a b J K : ℝ}

def near (g : SU2) (r : ℝ) := {h : SU2 | ‖h.val-g.val‖ < r}

lemma measurable (g : SU2) (r : ℝ) : MeasurableSet (near g r) :=
  (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet

lemma translate (g : SU2) (r : ℝ) : haar (near g r) = haar (cap r) := by
  rw [← (measurePreserving_mul_left haar g).measure_preimage (measurable g r).nullMeasurableSet]
  apply congrArg haar
  ext h
  change ‖g.val * h.val - g.val‖ < r ↔ chord h < r
  rw [Laplace.move]

def sectionAt (a r : ℝ) (g : SU2) :=
  {v : Vec | ‖g.val - (link v).val‖ < r} ∩ ball (0:Vec) a

lemma swap (ν : Measure Vec) [ν.IsAddHaarMeasure] (a r : ℝ) :
    (∫⁻ g : SU2, ν (sectionAt a r g) ∂haar) = haar (cap r) * ν (ball (0:Vec) a) := by
  let S : Set (SU2 × Vec) := {p | ‖p.1.val - (link p.2).val‖ < r}
  have hs : MeasurableSet S := (isOpen_lt
    ((continuous_subtype_val.comp continuous_fst).sub
      (Chart.link_smooth.continuous.comp continuous_snd)).norm continuous_const).measurableSet
  let n := ν.restrict (ball (0:Vec) a)
  calc
    _ = (haar.prod n) S := by
      rw [Measure.prod_apply hs]
      apply lintegral_congr_ae
      refine Eventually.of_forall fun g => ?_
      change ν (sectionAt a r g) = ν.restrict _ {v : Vec | ‖g.val - (link v).val‖ < r}
      have hm : MeasurableSet {v : Vec | ‖g.val - (link v).val‖ < r} := (isOpen_lt
        (continuous_const.sub Chart.link_smooth.continuous).norm continuous_const).measurableSet
      exact (Measure.restrict_apply hm).symm
    _ = ∫⁻ _v, haar (cap r) ∂n := by
      rw [Measure.prod_apply_symm hs]
      exact lintegral_congr_ae (Eventually.of_forall fun v => translate (link v) r)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

end Volume

end ChargeLimit.Gibbs
