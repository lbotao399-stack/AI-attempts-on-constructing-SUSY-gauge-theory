import HiddenMove
import HiddenRadius
import HiddenPacking
import HiddenVacuum
import HiddenScale

/-! # A microscopic obstruction to comparing hard and smooth cutoffs

No factorization of the Wilson measure or determinant is assumed. -/

namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
noncomputable section
variable {N : ℕ+} {t β : ℝ} {w : SU2 → ℝ}

theorem hidden_law (ht : 0 < t) (hu : 3*t ≤ 2) (hβ : 0 ≤ β) (hw : IsCutoff w)
    (hl : ∀ a, size a ≤ 4*t → w 1/2 ≤ w a ∧ w a ≤ 2*w 1)
    (F : GaugeField (N*2) → ℝ) (hn : ∀ U, 0 ≤ F U)
    (hf : Integrable (fun U => wilsonWeight β w U * F U) (gaugeMeasure (N*2)))
    (hi : ∀ U V, (∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) → F U = F V) :
    (1 + ((1/4)*Real.exp (-8*β*t^2))^6)^(N.val^4) *
      (∫ U in collar N t, wilsonWeight β w U * F U ∂gaugeMeasure (N*2)) ≤
      ∫ U, wilsonWeight β w U * F U ∂gaugeMeasure (N*2) := by
  obtain ⟨g,hg⟩ := hidden_radius ht.le hu
  rw [← show Fintype.card (Lattice N) = N.val^4 from YM.Lattice.site_card N]
  refine hidden_packing (fun x : Lattice N => hiddenEvent x t)
    (fun x => (hiddenEvent_closed x t).measurableSet) _ hf
    (fun U => mul_nonneg ((wilsonFamily N β hw).nonneg U) (hn U))
    (fun x => hiddenMove x g) (fun x => hiddenMove_preserving x g)
    (fun _ _ he _ hv => (hiddenEvent_other (Ne.symm he)).mpr hv)
    (fun _ _ hv => hiddenEvent_exit ht hg hv) (by positivity) ?_ _
    (collar_closed N t).measurableSet (Set.subset_iInter fun x => hiddenEvent_collar x)
  intro x U hv
  have he : F (hiddenMove x g U) = F U :=
    hi _ _ fun e he => hiddenMove_else e fun h => he ⟨x,h.symm⟩
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hiddenMove_wilson ht hβ hw hl hg hv) (hn U)

/-- The original massless vacuum, restricted to the event and divided by
the original finite-volume partition function, with its Berezin sign. -/
def hiddenCollarRatio (N : ℕ+) (β : ℝ) (w : SU2 → ℝ) (t : ℝ) : ℂ :=
  (∫ U in collar N t, ConnectedCutoff.reading (N:=N) β w (fun _ => 1) U ∂gaugeMeasure (N*2)) /
    latticeIntegral (N:=N) β w (fun _ => 1)

theorem hiddenCollarRatio_smooth (N : ℕ+) (ht : 0 < t) (hu : 3*t ≤ 2) (hβ : 0 ≤ β)
    (hw : IsCutoff w) (hl : ∀ a, size a ≤ 4*t → w 1/2 ≤ w a ∧ w a ≤ 2*w 1)
    {A : ℝ} (hA : A ≤ (1 + ((1/4)*Real.exp (-8*β*t^2))^6)^(N.val^4)) :
    A * ‖hiddenCollarRatio N β w t‖ ≤ 1 := by
  have hb := hidden_law ht hu hβ hw hl hiddenVacuum hiddenVacuum_nonneg
    (hiddenVacuum_weight_integrable N β hw) (fun _ _ h => hiddenVacuum_congr h)
  have hn : 0 ≤ ∫ U in collar N t, wilsonWeight β w U * hiddenVacuum U ∂gaugeMeasure (N*2) :=
    integral_nonneg fun U => mul_nonneg ((wilsonFamily N β hw).nonneg U) (hiddenVacuum_nonneg U)
  have hp := hiddenVacuum_partition_pos N β hw
  rw [hiddenCollarRatio,hiddenVacuum_setIntegral β hw,hiddenVacuum_partition N β hw,
    mul_div_mul_right _ _ mass_ne,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hn,Real.norm_of_nonneg hp.le,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  exact (mul_le_mul_of_nonneg_right hA hn).trans hb

open scoped ContDiff in
theorem hiddenCollarRatio_hard (N : ℕ+) (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (hs : t ≤ 1/2000) :
    hiddenCollarRatio N 0 (actionCutoff t b f) t = 1 := by
  obtain ⟨p,_,_,flat⟩ := plateau_exists (δ:=2*t) (by linarith) (by linarith)
  have h : ∀ g, size g ≤ t → p g = 1 := fun g hg => flat g (by linarith)
  have hn := (action_finite (N:=N) (b:=b) hf ht hs (tame_const 1)).2
  apply (div_eq_iff hn).mpr
  rw [one_mul]
  change _ = ∫ U, ConnectedCutoff.reading (N:=N) 0 (actionCutoff t b f) (fun _ => 1) U ∂gaugeMeasure (N*2)
  rw [restrict_action_reading h,← integral_indicator (collar_closed N t).measurableSet,
    Set.indicator_indicator,Set.inter_self]

end
end Paper.Occupied
