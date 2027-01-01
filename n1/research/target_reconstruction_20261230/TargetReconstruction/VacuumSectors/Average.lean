import TargetReconstruction.VacuumSectors.Nodes

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Paper
open scoped Topology SchwartzMap

variable {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
variable [MetricSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
variable {P : Measure S} {ν : Measure Y}

/-- Sampling a family at a measurable finite-valued argument preserves almost everywhere measurability. -/
private theorem measurable_sample {u : S → Y → ℂ}
    (h : ∀ y, AEMeasurable (fun s => u s y) P) (t : SimpleFunc Y Y) :
    AEMeasurable (fun p : S × Y => u p.1 (t p.2)) (P.prod ν) := by
  have eval : Measurable (fun p : (↥t.range → ℂ) × ↥t.range => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have vals : AEMeasurable (fun p : S × Y => fun i : ↥t.range => u p.1 i) (P.prod ν) :=
    aemeasurable_pi_lambda _ fun i => (h i).comp_fst
  have idx : Measurable (fun p : S × Y => (⟨t p.2, t.mem_range_self _⟩ : ↥t.range)) :=
    (t.measurable.comp measurable_snd).subtype_mk
  exact eval.comp_aemeasurable (vals.prodMk idx.aemeasurable)

/-- Simple approximations to the identity give joint almost everywhere measurability from the sections. -/
private theorem measurable_family {u : S → Y → ℂ} (hc : ∀ s, Continuous (u s))
    (h : ∀ y, AEMeasurable (fun s => u s y) P) :
    AEStronglyMeasurable (Function.uncurry u) (P.prod ν) := by
  have hid : StronglyMeasurable (id : Y → Y) := stronglyMeasurable_id
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (measurable_sample h (hid.approx n)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => ((hc p.1).tendsto p.2).comp (hid.tendsto_approx p.2)

variable {k : ℕ}

/-- The Euclidean embedding is continuous in all point coordinates. -/
private theorem continuous_euclidean : Continuous (@euclidean k) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  by_cases h : μ = 3 <;> simp only [euclidean, h, if_true, if_false] <;> fun_prop

/-- Strictly decreasing times put the Euclidean configuration in the tube. -/
private theorem ordered_mem_tube {y : Fin k → Space} (hy : ∀ i j, i < j → y j 3 < y i 3) :
    euclidean y ∈ Paper.tube k := by
  intro i j hij
  have lt : -y i 3 - -y j 3 < 0 := sub_neg.mpr (neg_lt_neg (hy i j hij))
  constructor
  · simpa [euclidean] using lt
  · simpa [lorentzForm, metric, Fin.sum_univ_four, euclidean, sq] using sq_pos_of_ne_zero lt.ne

/-- The test function makes the product continuous even outside the ordered configurations. -/
private theorem continuous_smeared {f : 𝓢(Fin k → Space, ℂ)} (hf : TimeOrdered f)
    {H : (Fin k → Fin 4 → ℂ) → ℂ} (h : ContinuousOn H (Paper.tube k)) :
    Continuous fun y => f y * H (euclidean y) := by
  let U := {y : Fin k → Space | ∀ i j, i < j → y j 3 < y i 3}
  have ho : IsOpen U := by
    simp only [U, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hc : ContinuousOn (fun y => H (euclidean y)) U :=
    h.comp continuous_euclidean.continuousOn fun _ hy => ordered_mem_tube hy
  exact (f.continuous.continuousOn.mul hc).continuous_of_tsupport_subset ho
    (tsupport_mul_subset_left.trans hf.2)

/-- A uniform bound on the image of the support gives integrability for the product measure. -/
private theorem integrable_smeared [IsProbabilityMeasure P]
    {F : S → (Fin k → Fin 4 → ℂ) → ℂ} (hc : ∀ s, ContinuousOn (F s) (Paper.tube k))
    (hi : ∀ z ∈ Paper.tube k, Integrable (fun s => F s z) P)
    (hb : ∀ K : Set (Fin k → Fin 4 → ℂ), IsCompact K → K ⊆ Paper.tube k →
      ∃ C : ℝ, ∀ s, ∀ z ∈ K, ‖F s z‖ ≤ C)
    {f : 𝓢(Fin k → Space, ℂ)} (hf : TimeOrdered f) :
    Integrable (Function.uncurry fun s y => f y * F s (euclidean y)) (P.prod volume) := by
  obtain ⟨C, hC⟩ := hb (euclidean '' tsupport f) (hf.1.isCompact.image continuous_euclidean)
    (Set.image_subset_iff.mpr fun _ hy => ordered_mem_tube (hf.2 hy))
  have hfi : Integrable f volume := f.continuous.integrable_of_hasCompactSupport hf.1
  refine ((hfi.norm.mul_const C).comp_snd P).mono' (measurable_family
    (fun s => continuous_smeared hf (hc s)) ?_) ?_
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact ((hi _ (ordered_mem_tube (hf.2 hy))).const_mul (f y)).aemeasurable
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · refine Eventually.of_forall fun ⟨s, y⟩ => ?_
    change ‖f y * F s (euclidean y)‖ ≤ ‖f y‖ * C
    by_cases hy : y ∈ tsupport f
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC s _ ⟨y, hy, rfl⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hy]

/-- Fubini exchanges the sector average and smearing at time-ordered Euclidean points. -/
theorem smearedAverage : SmearedAverage := by
  intro S _ P _ k F G hc hav hb f hf
  have hi := integrable_smeared (P := P) hc (fun z hz => (hav z hz).1) hb hf
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport f
  · simp only [integral_const_mul, (hav _ (ordered_mem_tube (hf.2 hy))).2]
  · simp [image_eq_zero_of_notMem_tsupport hy]

end TargetReconstruction.Donor
