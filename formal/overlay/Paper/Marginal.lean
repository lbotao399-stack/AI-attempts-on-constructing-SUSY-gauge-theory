import Paper.Retained

/-! # The scalar left after integrating the extra fine links

This is a function of the actual transports used by the gluino.
A different Wilson law on the retained grid cannot be substituted
by the Haar identity alone. -/

namespace Paper.Retained
open MeasureTheory
noncomputable section
variable {N : ℕ+}

/-- Average the given fine weight over one fibre. -/
def density (w : Weight N) (V : GaugeField N) : ℝ :=
  ∫ U, w.density (insert V U) ∂gaugeMeasure (N*2)

lemma slice (w : Weight N) (V : GaugeField N) :
    Continuous fun U => w.density (insert V U) :=
  w.continuous.comp (insert_continuous.comp (continuous_const.prodMk continuous_id))

theorem continuous (w : Weight N) : Continuous (density w) := by
  have m := continuous_parametric_integral_of_continuous
    (μ:=gaugeMeasure (N*2)) (f:=fun V U => w.density (insert V U))
    (w.continuous.comp insert_continuous) isCompact_univ
  simp only [setIntegral_univ] at m
  exact m

lemma nonnegative (w : Weight N) (V : GaugeField N) : 0 ≤ density w V :=
  integral_nonneg fun _ => w.nonneg _

/-- A positive fibre is equivalent to the existence of an admissible lift. -/
theorem positive_iff (w : Weight N) (V : GaugeField N) :
    0 < density w V ↔ ∃ U, fermionLinks U = V ∧ 0 < w.density U := by
  constructor
  · intro h
    by_contra! bad
    have z : (fun U => w.density (insert V U)) = fun _ => 0 := by
      funext U
      exact le_antisymm (bad _ (section_links V U)) (w.nonneg _)
    unfold density at h
    rw [z,integral_zero] at h
    exact lt_irrefl _ h
  · rintro ⟨U,rfl,hU⟩
    have e : insert (fermionLinks U) U = U := by
      funext ⟨y,i⟩
      by_cases h : ∃ x : Lattice N, fineSite x = y
      · obtain ⟨x,rfl⟩ := h
        rw [first,fermionLinks]
        group
      exact remaining _ _ _ _ h
    exact integral_pos_of_integrable_nonneg_nonzero (x:=U) (slice _ _)
      ((slice _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => w.nonneg _) (by rw [e]; exact hU.ne')

theorem regular (w : Weight N) {V : GaugeField N} (h : density w V ≠ 0) : Regular V := by
  obtain ⟨U,rfl,hu⟩ := (positive_iff w V).mp ((nonnegative w V).lt_of_ne h.symm)
  exact w.regular U hu.ne'

theorem free (w : Weight N) : 0 < density w (trivialField N) :=
  (positive_iff w _).mpr ⟨_,links_trivial,w.free⟩

lemma gauge_insert (t : Lattice (N*2) → SU2) (V : GaugeField N) (U : GaugeField (N*2)) :
    insert (gaugeTransform (t ∘ fineSite) V) (gaugeTransform t U) =
      gaugeTransform t (insert V U) := by
  funext ⟨y,i⟩
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [first,gaugeTransform,Function.comp_apply,site_twice]
    group
  rw [remaining _ _ _ _ h]
  simp only [gaugeTransform,remaining _ _ _ _ h]

/-- Every retained gauge change extends to the odd sites of the fine grid. -/
theorem invariant (w : Weight N) (t : Lattice N → SU2) (V : GaugeField N) :
    density w (gaugeTransform t V) = density w V := by
  let T := Function.extend fineSite t (fun _ => 1)
  have hT : T ∘ fineSite = t := funext (site_injective.extend_apply t (fun _ => 1))
  unfold density
  refine ((gauge_preserves T).integral_comp (gauge_embedding T) _).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have e := gauge_insert T V U
  rw [hT] at e
  dsimp only
  rw [e,w.invariant]

theorem total (w : Weight N) :
    (∫ V, density w V ∂gaugeMeasure N) = ∫ U, w.density U ∂gaugeMeasure (N*2) :=
  (disintegrate (w.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

end
end Paper.Retained
