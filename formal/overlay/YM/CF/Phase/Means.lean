--@upstream 1 16
/-- The auxiliary action is trivial. -/
lemma scaled_id (g : E) (x : Ballot) : scaledV g x = x :=
  Subtype.ext (by change acts (1 : Op Aux) x.val = x.val; exact act_one ..)

/-- Complex conjugation of an auxiliary vector. -/
def bar (x : Ballot) : Ballot :=
  ⟨WithLp.toLp 2 (fun i => star (x.val.ofLp i)), by
    have h := vote_unit x
    rw [EuclideanSpace.norm_eq] at h
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [EuclideanSpace.norm_eq]; simpa only [norm_star] using h⟩
lemma bar_bar (x : Ballot) : bar (bar x) = x := by
  apply Subtype.ext; apply PiLp.ext; intro i; exact star_star _
lemma bar_cont : Continuous bar := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_star.comp ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))

/-- A probability measure on the sphere that charges every open set. The gauge group does not
act on the auxiliary vectors and the pairing does not depend on them, so any such measure
serves. -/
def powder : Measure Ballot :=
  Measure.sum fun n : ℕ => (2⁻¹ : ENNReal)^(n+1) • Measure.dirac (TopologicalSpace.denseSeq Ballot n)
instance : IsProbabilityMeasure powder := ⟨by
  rw [powder, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.tsum_geometric_add_one _ |>.trans (by
    rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num))⟩
instance : powder.IsOpenPosMeasure := ⟨fun u hu ⟨x,hx⟩ h => by
  obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq Ballot).exists_mem_open hu ⟨x,hx⟩
  rw [powder, Measure.sum_apply _ hu.measurableSet, ENNReal.tsum_eq_zero] at h
  have := h n
  rw [Measure.smul_apply, Measure.dirac_apply' _ hu.measurableSet, Set.indicator_of_mem hn] at this
  simp at this⟩

/-- The same measure made symmetric under complex conjugation. -/
def cloud : Measure Ballot := (2⁻¹ : ENNReal) • (powder + powder.map bar)
instance : IsProbabilityMeasure (powder.map bar) :=
  Measure.isProbabilityMeasure_map bar_cont.aemeasurable
instance : IsProbabilityMeasure cloud := ⟨by
  rw [cloud, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
instance : cloud.IsOpenPosMeasure := ⟨fun u hu hne h => by
  rw [cloud, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero] at h
  exact hu.measure_ne_zero powder hne (h.resolve_left (by simp)).1⟩
lemma bar_map : MeasurePreserving bar cloud cloud := by
  refine ⟨bar_cont.measurable, ?_⟩
  unfold cloud
  rw [Measure.map_smul, Measure.map_add _ _ bar_cont.measurable,
    Measure.map_map bar_cont.measurable bar_cont.measurable,
    show bar ∘ bar = id from funext bar_bar, Measure.map_id, add_comm]
--@upstream 25 36
  rw [show scaledV g = id from funext (scaled_id g)]; exact MeasurePreserving.id _
--@upstream 42 69
