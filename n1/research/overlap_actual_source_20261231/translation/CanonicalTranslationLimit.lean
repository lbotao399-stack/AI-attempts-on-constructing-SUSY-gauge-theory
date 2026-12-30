import Step16CompactBinding
import HierarchyTranslationLaws
import SchwartzTranslationContinuity
import CutoffConvergence

/-! Actual Step17 limit transfer for the full joint-test hierarchy. The
microscopic covariance is for the corrected source polynomial (Translations
(5), (7)), not a claim that the unaveraged finite coincident prescription is
invariant. We use the same selected cutoff/period sequence and the actual
compact extension of Step16. Only sufficiently large periods are required
for each fixed enlarged support box, and no cutoff bound uniform in the
period is introduced. -/
noncomputable section
open Filter Step16Joint Step18Prep Step18.Canonical
open scoped Topology SchwartzMap ContDiff
namespace Step17Prep

def meshVector (a : ℝ) (d : Fin 4 → ℤ) : Paper.Space :=
  WithLp.toLp 2 fun μ => a * (d μ : ℝ)

/-- The actual nearest mesh displacement on all four axes. -/
def meshIndex (a : ℝ) (v : Paper.Space) (μ : Fin 4) : ℤ := ⌊v μ / a⌋

theorem meshVector_tendsto {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (halim : Tendsto a atTop (𝓝 0)) (v : Paper.Space) :
    Tendsto (fun j => meshVector (a j) (meshIndex (a j) v)) atTop (𝓝 v) := by
  have hμ (μ : Fin 4) : Tendsto (fun j => a j * (meshIndex (a j) v μ : ℝ)) atTop (𝓝 (v μ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ halim
    intro j
    unfold meshIndex
    have h1 := Int.floor_le (v μ / a j)
    have h2 := Int.lt_floor_add_one (v μ / a j)
    rw [le_div_iff₀ (ha j)] at h1
    rw [div_lt_iff₀ (ha j)] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have h := (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).tendsto (fun μ => v μ)
  exact h.comp (tendsto_pi_nhds.mpr hμ)

/-- Translation of the exact Step16 compact joint-test submodule. -/
def translateCompact {k : ℕ} (v : Paper.Space) (f : compactTests k) : compactTests k :=
  ⟨translateTest v f.val, f.property.comp_homeomorph (Homeomorph.subRight (fun _ : Fin k => v))⟩

@[simp] theorem translateCompact_val {k : ℕ} (v : Paper.Space) (f : compactTests k) :
    (translateCompact v f).val = translateTest v f.val := rfl

private theorem constConfiguration_norm_le {k : ℕ} (v : Paper.Space) :
    ‖fun _ : Fin k => v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl

/-- One enlarged support box works for all bounded translations, no separation
assumption on insertions. -/
theorem translateCompact_support_bound {k : ℕ} (f : compactTests k)
    (v : Paper.Space) (B : ℝ) (hf : tsupport f.val ⊆ Metric.closedBall 0 B) :
    tsupport (translateCompact v f).val ⊆ Metric.closedBall 0 (B + ‖v‖) := by
  intro x hx
  have hy : x - (fun _ : Fin k => v) ∈ tsupport f.val := by
    change x ∈ tsupport ((f.val : Configuration k → ℂ) ∘ (Homeomorph.subRight (fun _ : Fin k => v))) at hx
    rw [tsupport_comp_eq_preimage] at hx
    exact hx
  have hb : ‖x - (fun _ : Fin k => v)‖ ≤ B := by simpa using hf hy
  change dist x 0 ≤ _
  rw [dist_zero_right]
  calc
    ‖x‖ = ‖(x - (fun _ : Fin k => v)) + (fun _ : Fin k => v)‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - (fun _ : Fin k => v)‖ + ‖fun _ : Fin k => v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hb (constConfiguration_norm_le v)

/-- Translation-continuity in the exact existing Schwartz topology. -/
theorem compactTranslate_tendsto {k : ℕ} (f : compactTests k)
    {z : ℕ → Paper.Space} {v : Paper.Space} (hz : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun j => (translateCompact (z j) f).val) atTop (𝓝 (translateCompact v f).val) :=
  (translateTest_continuous f.val).continuousAt.tendsto.comp hz

/-- The finite C^r sup estimate of the source can be paid by the sum of
finitely many unweighted Schwartz seminorms on this exact joint test. -/
def derivativeBudget {k : ℕ} (r : ℕ) (f : JointTest k) : ℝ :=
  ∑ j ∈ Finset.range (r+1), SchwartzMap.seminorm ℂ 0 j f

theorem derivativeBudget_nonneg {k : ℕ} (r : ℕ) (f : JointTest k) :
    0 ≤ derivativeBudget r f := by unfold derivativeBudget; positivity

theorem derivative_le_budget {k : ℕ} (r : ℕ) (f : JointTest k)
    (j : ℕ) (hj : j ≤ r) (x : Configuration k) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ derivativeBudget r f := by
  apply (f.norm_iteratedFDeriv_le_seminorm ℂ j x).trans
  exact Finset.single_le_sum (fun i _ => apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem derivativeBudget_continuous {k : ℕ} (r : ℕ) :
    Continuous (derivativeBudget r : JointTest k → ℝ) := by
  unfold derivativeBudget
  apply continuous_finsetSum
  intro j hj
  exact (schwartz_withSeminorms ℂ (Configuration k) ℂ).continuous_seminorm (0,j)

@[simp] theorem derivativeBudget_zero {k : ℕ} (r : ℕ) : derivativeBudget r (0 : JointTest k) = 0 := by
  simp [derivativeBudget]

/-- The actual corrected microscopic compact source and its common selected
cutoff/volume limits. The physical source suppliers are exactly the local
microscopic translation identity and the C^r estimate for the *same* Q.
The source may have contact terms; no literal Target equality at coincidence
and no source positivity is assumed here. -/
structure TranslationData (d16 : Step16CompactData) where
  a : ℕ → ℕ → ℝ
  a_pos : ∀ p j, 0 < a p j
  a_limit : ∀ p, Tendsto (a p) atTop (𝓝 0)
  cutoff : ℕ → ℕ → (k : ℕ) → (Fin k → Paper.Field) → compactTests k →ₗ[ℂ] ℂ
  period : ℕ → (k : ℕ) → (Fin k → Paper.Field) → compactTests k →ₗ[ℂ] ℂ
  cutoff_limit : ∀ p k l f, Tendsto (fun j => cutoff p j k l f) atTop (𝓝 (period p k l f))
  volume_limit : ∀ k l f, Tendsto (fun p => period p k l f) atTop (𝓝 (d16.limit k l f))
  -- Quantifier order: large enough period for a fixed enlarged box, then
  -- fixed p, finite r and C, eventual cutoff. No uniform p estimate here.
  uniform : ∀ k l (B : ℝ), ∀ᶠ p in atTop,
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j in atTop,
      ∀ (f : compactTests k), tsupport f.val ⊆ Metric.closedBall 0 B →
      ∀ M : ℝ, 0 ≤ M → (∀ i ≤ r, ∀ x, ‖iteratedFDeriv ℝ i f.val x‖ ≤ M) →
      ‖cutoff p j k l f‖ ≤ C * M
  microscopic : ∀ k l (B : ℝ), ∀ᶠ p in atTop, ∀ᶠ j in atTop,
    ∀ (d : Fin 4 → ℤ) (f : compactTests k),
      tsupport f.val ⊆ Metric.closedBall 0 B →
      tsupport (translateCompact (meshVector (a p j) d) f).val ⊆ Metric.closedBall 0 B →
      cutoff p j k l (translateCompact (meshVector (a p j) d) f) = cutoff p j k l f

/-- At every sufficiently large fixed period, integer-mesh invariance plus
the uniform bound proves all real common translations of a fixed compact test. -/
theorem TranslationData.period_invariant {d16 : Step16CompactData}
    (D : TranslationData d16) (k : ℕ) (l : Fin k → Paper.Field)
    (f : compactTests k) (v : Paper.Space) :
    ∀ᶠ p in atTop, D.period p k l (translateCompact v f) = D.period p k l f := by
  obtain ⟨B,hB⟩ := f.property.isCompact.isBounded.subset_closedBall (0 : Configuration k)
  let Cbox := B + ‖v‖ + 1
  have hbase : tsupport f.val ⊆ Metric.closedBall 0 Cbox := by
    intro x hx; exact (Metric.closedBall_subset_closedBall (by dsimp [Cbox]; linarith [norm_nonneg v])) (hB hx)
  have htbase : tsupport (translateCompact v f).val ⊆ Metric.closedBall 0 Cbox := by
    exact (translateCompact_support_bound f v B hB).trans (Metric.closedBall_subset_closedBall (by dsimp [Cbox]; linarith))
  filter_upwards [D.uniform k l Cbox, D.microscopic k l Cbox] with p hu hm
  obtain ⟨r,C,hC,hbound⟩ := hu
  let z : ℕ → Paper.Space := fun j => meshVector (D.a p j) (meshIndex (D.a p j) v)
  have hz : Tendsto z atTop (𝓝 v) := meshVector_tendsto (D.a_pos p) (D.a_limit p) v
  have hzB : ∀ᶠ j in atTop, ‖z j‖ ≤ ‖v‖ + 1 := by
    filter_upwards [hz.norm.eventually_lt_const (show ‖v‖ < ‖v‖+1 by linarith)] with j hj
    exact hj.le
  let fz := fun j => translateCompact (z j) f
  let fv := translateCompact v f
  have hfzB : ∀ᶠ j in atTop, tsupport (fz j).val ⊆ Metric.closedBall 0 Cbox := by
    filter_upwards [hzB] with j hj
    exact (translateCompact_support_bound f (z j) B hB).trans (Metric.closedBall_subset_closedBall (by dsimp [Cbox]; linarith))
  have hdiff : Tendsto (fun j => (fz j - fv).val) atTop (𝓝 0) := by
    have h := (compactTranslate_tendsto f hz).sub (tendsto_const_nhds (x := fv.val))
    simpa [fz, fv] using h
  have hsmall : Tendsto (fun j => C * derivativeBudget r (fz j-fv).val) atTop (𝓝 0) := by
    have h := ((derivativeBudget_continuous r).tendsto (0 : JointTest k)).comp hdiff
    simpa [Function.comp_def] using h.const_mul C
  have herr : Tendsto (fun j => D.cutoff p j k l (fz j) - D.cutoff p j k l fv) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [hbound,hfzB] with j hb hj
    rw [← map_sub]
    have hsupport : tsupport (fz j-fv).val ⊆ Metric.closedBall 0 Cbox := by
      exact (tsupport_sub (fz j).val fv.val).trans (Set.union_subset hj htbase)
    exact hb _ hsupport _ (derivativeBudget_nonneg r _) (fun i hi x => derivative_le_budget r _ i hi x)
  have herr' : Tendsto (fun j => D.cutoff p j k l f - D.cutoff p j k l fv) atTop (𝓝 0) := by
    apply herr.congr'
    filter_upwards [hm,hfzB] with j hj hfz
    rw [hj (meshIndex (D.a p j) v) f hbase hfz]
  have hlim := (D.cutoff_limit p k l f).sub (D.cutoff_limit p k l fv)
  have he := tendsto_nhds_unique hlim herr'
  exact (eq_of_sub_eq_zero he).symm

/-- Pass the period limit only after the fixed-period cutoff limit. -/
theorem TranslationData.compact_limit_invariant {d16 : Step16CompactData}
    (D : TranslationData d16) (k : ℕ) (l : Fin k → Paper.Field)
    (f : compactTests k) (v : Paper.Space) :
    d16.limit k l (translateCompact v f) = d16.limit k l f := by
  apply tendsto_nhds_unique (D.volume_limit k l (translateCompact v f))
  exact (D.volume_limit k l f).congr' ((D.period_invariant k l f v).mono (fun p h => h.symm))

/-- The Step16 extension is continuous, and the proved compact cutoffs
are dense in the full joint Schwartz topology. Hence no further translation
hypothesis on the noncompact hierarchy is needed. -/
theorem TranslationData.hierarchy_invariant {d16 : Step16CompactData}
    (D : TranslationData d16) : HierarchyTranslationInvariant d16.hierarchy := by
  intro k l f v
  let fc : ℕ → compactTests k := fun j => ⟨compactCutoff j f, compactCutoff_hasCompactSupport j f⟩
  have hfc : Tendsto (fun j => (fc j).val) atTop (𝓝 f) := compactCutoff_tendsto f
  have ht : Tendsto (fun j => d16.hierarchy k l (translateTest v (fc j).val)) atTop
      (𝓝 (d16.hierarchy k l (translateTest v f))) := by
    exact (d16.hierarchy k l).continuous.continuousAt.tendsto.comp
      ((SchwartzMap.compSubConstCLM ℂ (fun _ : Fin k => v)).continuous.continuousAt.tendsto.comp hfc)
  have hf : Tendsto (fun j => d16.hierarchy k l (fc j).val) atTop (𝓝 (d16.hierarchy k l f)) :=
    (d16.hierarchy k l).continuous.continuousAt.tendsto.comp hfc
  apply tendsto_nhds_unique ht
  apply hf.congr'
  filter_upwards [] with j
  rw [show translateTest v (fc j).val = (translateCompact v (fc j)).val from rfl,
    d16.hierarchy_agrees k l (fc j), d16.hierarchy_agrees k l (translateCompact v (fc j)),
    D.compact_limit_invariant]

#print axioms meshVector_tendsto
#print axioms translateCompact_support_bound
#print axioms compactTranslate_tendsto
#print axioms derivative_le_budget
#print axioms TranslationData.period_invariant
#print axioms TranslationData.compact_limit_invariant
#print axioms TranslationData.hierarchy_invariant
end Step17Prep
