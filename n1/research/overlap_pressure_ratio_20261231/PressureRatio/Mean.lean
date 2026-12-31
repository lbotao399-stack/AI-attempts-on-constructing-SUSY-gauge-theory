import PressureRatio.Montel
import PressureRatio.Negative
import PressureRatio.Transfer

/-! The diagonal clipped sample tends to zero in mean. The two signs use the same tilt and the limits of the same cutoff sequence. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

open Recon.Family

variable {D P : Limits}

def measured (X : Model) (u : ℕ → ℝ) (D P : Limits) (i : ℕ) :=
  sampleLoss (row X (u i)) (D i) (P i) 1 i

theorem integrable (g : Input X u) (s : Simultaneous X u c D P) (hc : StrictMono c) (i : ℕ) :
    IntegrableOn (measured X u D P i) (coreWindow X) :=
  real_integrable_sample (X := row X (u i)) (at_row g i) (s i) hc i

theorem mean (g : Input X u) (s : Simultaneous X u c D P) (hc : StrictMono c) :
    Tendsto (fun i => ∫ x in coreWindow X, measured X u D P i x) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact .of_forall fun i => hb.trans_le (integral_nonneg
      (sample_nn (row X (u i)) (D i) (P i) 1 i))
  intro ε he
  have e := half_pos he
  filter_upwards [small_limits g e,transfer g (negative g) _ e] with i k j
  have a := at_row g i
  have v := real_on_clip a (s i) hc i (real_core_width a).le (real_core_sub a) continuous_id
  have w := (real_lower_clip a (s i) hc i).1
  let Y := row X (u i)
  have p : (∫ x in coreWindow Y, clip (velocity Y (D i) (P i) 1 i x)) ≤ ε/2 :=
    le_of_tendsto v.2 (hc.tendsto_atTop.eventually j)
  have n : (∫ x in coreWindow Y, clip (-velocity Y (D i) (P i) 1 i x)) < ε/2 :=
    lt_of_le_of_lt (setIntegral_mono_set w (.of_forall fun _ => clip_nonneg _)
      (.of_forall fun _ => @real_core_sub _ a _)) (k hc (s i))
  change (∫ x in coreWindow Y, sampleLoss Y (D i) (P i) 1 i x) < ε
  unfold sampleLoss
  have v' : IntegrableOn (fun x => clip (velocity Y (D i) (P i) 1 i x)) (coreWindow Y) := v.1
  rw [integral_add v' (w.mono_set (real_core_sub a))]
  exact (add_lt_add_of_le_of_lt p n).trans_eq (add_halves ε)

theorem in_measure (g : Input X u) (s : Simultaneous X u c D P) (hc : StrictMono c) :
    TendstoInMeasure (volume.restrict (coreWindow X))
      (measured X u D P) atTop (fun _ => (0 : ℝ)) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun i => (integrable g s hc i).aestronglyMeasurable) aestronglyMeasurable_const ?_
  have v := ENNReal.tendsto_ofReal (mean g s hc)
  rw [ENNReal.ofReal_zero] at v
  have m : Tendsto (fun i => ∫⁻ x in coreWindow X, ‖measured X u D P i x‖ₑ) atTop (𝓝 0) := by
    apply v.congr
    intro i
    have h := sample_nn (row X (u i)) (D i) (P i) 1 i
    rw [ofReal_integral_eq_lintegral_ofReal (integrable g s hc i) (.of_forall h)]
    exact lintegral_congr fun x => (Real.enorm_eq_ofReal (h x)).symm
  simpa [eLpNorm_one_eq_lintegral_enorm] using m

end PressureRatio

#print axioms PressureRatio.integrable
#print axioms PressureRatio.mean
#print axioms PressureRatio.in_measure
