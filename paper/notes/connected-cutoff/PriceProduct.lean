import PriceMatched
import CoreRatio

/-! # Exact full plaquette product in the two gauge conventions

The normalization applies on the whole configuration space, including at
zeros of the regulator. The exponential correction is asserted on the
closed collar, with all positively oriented plaquettes included once. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Paper.Occupied
open YM YM.CF YM.RG ConnectedCutoff

variable {N : ℕ+} {w : SU2 → ℝ} {f : ℝ → ℝ} {d t : ℝ}

theorem price_face_count (N : ℕ+) :
    Fintype.card (WilsonStartup.Cell N) = N.val ^ 4 * 6 := by
  change Fintype.card (YM.Lattice.Site N × YM.Lattice.PlaqAxes) = _
  rw [Fintype.card_prod,YM.Lattice.site_card,
    show Fintype.card YM.Lattice.PlaqAxes = 6 by decide]

theorem price_wilson_faces (β : ℝ) (w : SU2 → ℝ) (A : GaugeField N) :
    wilsonWeight β w A = ∏ p : WilsonStartup.Cell N,
      hiddenWeight β w (plaquette A p.1 p.2.val.1 p.2.val.2) := by
  rw [wilsonWeight,Fintype.prod_prod_type,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype (p := fun z : Fin 4 × Fin 4 => z.1 < z.2) _
    (fun z => by simp) (fun z => hiddenWeight β w (plaquette A x z.1 z.2))

/-- Recover the original Wilson weight from the normalized face factors. -/
theorem price_core_product (β : ℝ) (hw : IsCutoff w) (A : GaugeField N) :
    (Real.exp β * w 1) ^ Fintype.card (WilsonStartup.Cell N) *
      (∏ p : WilsonStartup.Cell N, coreSmooth β w (plaquette A p.1 p.2.val.1 p.2.val.2)) =
    wilsonWeight β w A := by
  have hc : (∏ _p : WilsonStartup.Cell N, Real.exp β * w 1) =
      (Real.exp β * w 1) ^ Fintype.card (WilsonStartup.Cell N) := by
    rw [Finset.prod_const,Finset.card_univ]
  have he : (Real.exp β * w 1) * (Real.exp (-β) / w 1) = 1 := by
    rw [mul_div_assoc',mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,
      one_mul,div_self hw.one.ne']
  rw [price_wilson_faces,← hc,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [coreSmooth_eq,Pi.smul_apply,smul_eq_mul,← mul_assoc,he,one_mul]

/-- The finite product on a healthy configuration has the exact bare
action and the sum of the same local corrections used in the budget. -/
theorem priceCorrection_product (D : Clip) (A : GaugeField N) (hw : IsCutoff w) (b : ℝ)
    (hA : ∀ p : WilsonStartup.Cell N, size (plaquette A p.1 p.2.val.1 p.2.val.2) ≤ t)
    (h : ∀ g, size g ≤ t → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    (∏ p : WilsonStartup.Cell N, coreSmooth (b-d) w (plaquette A p.1 p.2.val.1 p.2.val.2)) =
      Real.exp (-(b * bareGauge D (portLinks A)) +
        ∑ p : WilsonStartup.Cell N, priceCorrection SU.group f (b*(1-D.direct)) p
          (portLinks A)) := by
  rw [bare_sum,← neg_mul,Finset.mul_sum,Real.exp_add,Real.exp_sum,Real.exp_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [priceCorrection_ratio D p A hw b (hA p) h,actionCutoff,if_pos (hA p)]

theorem price_wilson_collar (D : Clip) (A : GaugeField (N*2)) (hw : IsCutoff w) (b : ℝ)
    (hA : A ∈ collar N t)
    (h : ∀ g, size g ≤ t → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    wilsonWeight (b-d) w A =
      (Real.exp (b-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (N*2)) *
      Real.exp (-(b * bareGauge D (portLinks A)) +
        ∑ p : WilsonStartup.Cell (N*2), priceCorrection SU.group f (b*(1-D.direct)) p
          (portLinks A)) := by
  have hp (p : WilsonStartup.Cell (N*2)) :
      size (plaquette A p.1 p.2.val.1 p.2.val.2) ≤ t :=
    hA (p.1,p.2.val.1,p.2.val.2) p.2.property
  rw [← price_core_product (b-d) hw A,priceCorrection_product D A hw b hp h]

/-- Pointwise equality on the full doubled link space after restricting
the smooth side to the same event as the sharp law. -/
theorem price_wilson_indicator (D : Clip) (A : GaugeField (N*2)) (hw : IsCutoff w) (b : ℝ)
    (h : ∀ g, size g ≤ t → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    (collar N t).indicator (wilsonWeight (b-d) w) A =
      (Real.exp (b-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (N*2)) *
      (wilsonWeight 0 (actionCutoff t b (flowAction D)) A *
        Real.exp (∑ p : WilsonStartup.Cell (N*2), priceCorrection SU.group f
          (b*(1-D.direct)) p (portLinks A))) := by
  rw [bare_weight]
  by_cases hA : A ∈ collar N t
  · rw [Set.indicator_of_mem hA,if_pos ((faceMask_iff A t).mpr hA),
      price_wilson_collar D A hw b hA h,Real.exp_add]
  · rw [Set.indicator_of_notMem hA,if_neg (mt (faceMask_iff A t).mp hA),zero_mul,mul_zero]

end Paper.Occupied
end
