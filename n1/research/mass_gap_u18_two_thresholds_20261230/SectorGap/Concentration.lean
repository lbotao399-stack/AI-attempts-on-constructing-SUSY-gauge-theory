import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# One sequence of short distances in almost every sector

The first limit is for the mixture. The second is for its reflected words,
at each fixed separation, followed by sending the separation to infinity.
No connected subtraction takes place under an integral over vacua.
-/

noncomputable section

open scoped InnerProductSpace Topology
open Filter MeasureTheory

namespace SectorGap

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]

/-- Y is the observable, R its reflected square (real part), r the reflected
free moment and c the limiting free value. There is no convergence hypothesis
in any individual sector. The two indices are scale and separation. -/
structure ReflectionEstimate (μ : Measure Λ) (Y : ℕ → Λ → ℂ) (c : ℂ) : Prop where
  integrable : ∀ q, Integrable (Y q) μ
  first : Tendsto (fun q => ∫ a, Y q a ∂μ) atTop (𝓝 c)
  reflected : ∃ (R : ℕ → ℕ → Λ → ℝ) (r : ℕ → ℝ),
    (∀ q t, Integrable (R q t) μ) ∧
    (∀ q t, ∀ᵐ a ∂μ, ‖Y q a‖ ^ 2 ≤ R q t a) ∧
    (∀ t, Tendsto (fun q => ∫ a, R q t a ∂μ) atTop (𝓝 (r t))) ∧
    Tendsto r atTop (𝓝 (‖c‖ ^ 2))

namespace ReflectionEstimate

variable {Y : ℕ → Λ → ℂ} {c : ℂ} (h : ReflectionEstimate μ Y c)

include h in
theorem square (q : ℕ) : Integrable (fun a => ‖Y q a‖ ^ 2) μ := by
  obtain ⟨R, _, i, b, -⟩ := h.reflected
  have m := (h.integrable q).aestronglyMeasurable.norm
  refine (i q 0).mono' (by simpa only [sq] using m.mul m) ?_
  filter_upwards [b q 0] with a ha
  rwa [Real.norm_of_nonneg (sq_nonneg (‖Y q a‖ : ℝ))]

include h in
theorem error (q : ℕ) : Integrable (fun a => ‖c - Y q a‖ ^ 2) μ := by
  simp_rw [norm_sub_sq_real]
  have i : Integrable (fun a => ⟪c, Y q a⟫_ℝ) μ := (h.integrable q).const_inner c
  exact ((integrable_const _).sub (i.const_mul _)).add (h.square q)

include h in
/-- For each tolerance, first choose a fixed separation. Only then send the
scale index to infinity. No uniformity in the separation is required. -/
theorem variance : Tendsto (fun q => ∫ a, ‖c - Y q a‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨R, r, i, b, lim, far⟩ := h.reflected
  have m : Tendsto (fun q => ⟪c, ∫ a, Y q a ∂μ⟫_ℝ) atTop (𝓝 (‖c‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact tendsto_const_nhds.inner h.first
  refine tendsto_order.2 ⟨fun z hz => Eventually.of_forall fun q =>
    hz.trans_le (integral_nonneg fun _ => sq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨t, ht⟩ := (far.eventually (gt_mem_nhds (show ‖c‖ ^ 2 < ‖c‖ ^ 2 + ε from
    lt_add_of_pos_right _ hε))).exists
  have bound := (tendsto_const_nhds (x := ‖c‖ ^ 2) |>.sub
    (m.const_mul (2 : ℝ))).add (lim t)
  have lt : ‖c‖ ^ 2 - 2 * ‖c‖ ^ 2 + r t < ε := by
    change r t < ‖c‖ ^ 2 + ε at ht
    linarith
  filter_upwards [bound.eventually (gt_mem_nhds lt)] with q hq
  have u : Integrable (fun a => ⟪c, Y q a⟫_ℝ) μ := (h.integrable q).const_inner c
  have u' : (∫ _ : Λ, ‖c‖ ^ 2 ∂μ) = ‖c‖ ^ 2 := by simp [integral_const, measureReal_def]
  simp_rw [norm_sub_sq_real]
  rw [integral_add ((integrable_const (‖c‖^2)).sub' (u.const_mul (2 : ℝ))) (h.square q),
    integral_sub (integrable_const (‖c‖^2)) (u.const_mul (2 : ℝ)), u', integral_const_mul,
    integral_inner (h.integrable q)]
  exact lt_of_le_of_lt (add_le_add le_rfl (integral_mono_ae (h.square q) (i q t) (b q t))) hq

end ReflectionEstimate

omit [IsProbabilityMeasure μ] in
/-- A nonnegative cost is small in the ordered pair of limits. Choose
one subsequence on which the cost is small almost everywhere. -/
theorem diagonal_cost {E : ℕ → ℕ → Λ → ℝ} {r : ℕ → ℝ}
    (nz : ∀ j q a, 0 ≤ E j q a)
    (int : ∀ j q, Integrable (E j q) μ)
    (lim : ∀ j, Tendsto (fun q => ∫ a, E j q a ∂μ) atTop (𝓝 (r j)))
    (last : Tendsto r atTop (𝓝 0)) :
    ∃ n q : ℕ → ℕ, StrictMono n ∧ StrictMono q ∧
      ∀ᵐ a ∂μ, Tendsto (fun k => E (n k) (q k) a) atTop (𝓝 0) := by
  have small (j : ℕ) : ∀ᶠ q in atTop, (∫ a, E j q a ∂μ) < r j + 1 / ((j : ℝ) + 1) :=
    (lim j).eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨p, inc, hp⟩ := extraction_forall_of_eventually small
  have conv : Tendsto (fun j => ∫ a, E j (p j) a ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using last.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun _ => integral_nonneg (nz _ _)) fun j => (hp j).le
  have tm : TendstoInMeasure μ (fun j => E j (p j)) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun j => (int j (p j)).aestronglyMeasurable) aestronglyMeasurable_zero ?_
    have eq (j) : eLpNorm (E j (p j) - 0) 1 μ = ENNReal.ofReal (∫ a, E j (p j) a ∂μ) := by
      rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (int j (p j))]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (nz j (p j) _)]
    simp_rw [eq]
    simpa using (ENNReal.continuous_ofReal.tendsto 0).comp conv
  obtain ⟨n, hn, good⟩ := tm.exists_seq_tendsto_ae
  exact ⟨n, p ∘ n, hn, inc.comp hn, good⟩

/-- Add a single nonnegative comparison to the finitely many second moments.
The comparison only needs a first moment. In the collision test it is the
squared norm of the difference between a product and a single field. -/
theorem diagonal_with {ι : Type*} [Fintype ι] {Y : ℕ → ι → ℕ → Λ → ℂ}
    {c : ℕ → ι → ℂ} {z : ι → ℂ}
    (h : ∀ j i, ReflectionEstimate μ (Y j i) (c j i))
    (target : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (z i)))
    {W : ℕ → ℕ → Λ → ℝ} {r : ℕ → ℝ}
    (nz : ∀ j q a, 0 ≤ W j q a)
    (int : ∀ j q, Integrable (W j q) μ)
    (lim : ∀ j, Tendsto (fun q => ∫ a, W j q a ∂μ) atTop (𝓝 (r j)))
    (last : Tendsto r atTop (𝓝 0)) :
    ∃ n q : ℕ → ℕ, StrictMono n ∧ StrictMono q ∧
      ∀ᵐ a ∂μ, Tendsto (fun k => W (n k) (q k) a) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun k => Y (n k) i (q k) a) atTop (𝓝 (z i)) := by
  let E (j q : ℕ) (a : Λ) := ∑ i, ‖c j i - Y j i q a‖ ^ 2
  have ne (j q a) : 0 ≤ E j q a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ie (j q) : Integrable (E j q) μ :=
    integrable_finset_sum _ fun i _ => (h j i).error q
  have le (j) : Tendsto (fun q => ∫ a, E j q a ∂μ) atTop (𝓝 0) := by
    have eq (q) : (∫ a, E j q a ∂μ) = ∑ i, ∫ a, ‖c j i - Y j i q a‖ ^ 2 ∂μ :=
      integral_finset_sum _ fun i _ => (h j i).error q
    simp_rw [eq]
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun i _ => (h j i).variance)
  have both j : Tendsto (fun q => ∫ a, W j q a + E j q a ∂μ) atTop (𝓝 (r j)) := by
    simp_rw [integral_add (int j _) (ie j _)]
    simpa only [add_zero] using (lim j).add (le j)
  obtain ⟨n, p, hn, hp, good⟩ := diagonal_cost
    (E := fun j q a => W j q a + E j q a)
    (fun j q a => add_nonneg (nz j q a) (ne j q a))
    (fun j q => (int j q).add (ie j q)) both last
  refine ⟨n, p, hn, hp, good.mono ?_⟩
  intro a ha
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun k => nz _ _ _) (fun k => le_add_of_nonneg_right (ne _ _ _)), ?_⟩
  intro i
  have he : Tendsto (fun k => E (n k) (p k) a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun k => ne _ _ _) (fun k => le_add_of_nonneg_left (nz _ _ _))
  have sq : Tendsto (fun k => ‖c (n k) i - Y (n k) i (p k) a‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => sq_nonneg _) (fun k => Finset.single_le_sum (f := fun t =>
        ‖c (n k) t - Y (n k) t (p k) a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have err : Tendsto (fun k => c (n k) i - Y (n k) i (p k) a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)]
      using (Real.continuous_sqrt.tendsto 0).comp sq
  have l := ((target i).comp hn.tendsto_atTop).sub err
  simpa only [Function.comp_def, sub_zero, sub_sub_cancel] using l

/-- All indices are chosen from the averaged estimates. The widths and
the physical scales can have different cofinal sequences. In particular
no rate of convergence uniform in the bump width is required. -/
theorem diagonal {ι : Type*} [Fintype ι] {Y : ℕ → ι → ℕ → Λ → ℂ}
    {c : ℕ → ι → ℂ} {z : ι → ℂ}
    (h : ∀ j i, ReflectionEstimate μ (Y j i) (c j i))
    (target : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (z i))) :
    ∃ n q : ℕ → ℕ, StrictMono n ∧ StrictMono q ∧
      ∀ᵐ a ∂μ, ∀ i, Tendsto (fun k => Y (n k) i (q k) a) atTop (𝓝 (z i)) := by
  obtain ⟨n, p, hn, hp, good⟩ := diagonal_with h target
    (W := fun _ _ _ => 0) (r := fun _ => 0) (fun _ _ _ => le_rfl)
    (fun _ _ => integrable_const _) (fun _ => by simp) tendsto_const_nhds
  exact ⟨n, p, hn, hp, good.mono fun _ ha => ha.2⟩

/-- A single physical subsequence at a fixed width. -/
theorem simultaneous {ι : Type*} [Fintype ι] {Y : ι → ℕ → Λ → ℂ} {c : ι → ℂ}
    (h : ∀ i, ReflectionEstimate μ (Y i) (c i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ a ∂μ, ∀ i, Tendsto (fun j => Y i (ns j) a) atTop (𝓝 (c i)) := by
  obtain ⟨_, ns, _, mono, ae⟩ := diagonal (Y := fun _ => Y) (c := fun _ => c) (z := c)
    (fun _ => h) (fun _ => tendsto_const_nhds)
  exact ⟨ns, mono, ae⟩

/-- Slot 0 indexes the four-point word. The next six slots are its pairs
in order 01, 23, 02, 13, 03, 12. -/
def defect (z : Fin 7 → ℂ) : ℂ :=
  z 0 - (z 1 * z 2 + z 3 * z 4 + z 5 * z 6)

/-- This conclusion also works for a non-atomic probability measure and
a nonmeasurable predicate on the sectors. -/
theorem exclude_gauss {Y : Fin 7 → ℕ → Λ → ℂ} {c : Fin 7 → ℂ}
    (h : ∀ i, ReflectionEstimate μ (Y i) (c i)) (d : defect c ≠ 0)
    {Gaussian : Λ → Prop}
    (test : ∀ᵐ a ∂μ, Gaussian a → ∀ q, defect (fun i => Y i q a) = 0) :
    ∀ᵐ a ∂μ, ¬ Gaussian a := by
  obtain ⟨ns, -, hs⟩ := simultaneous h
  filter_upwards [hs, test] with a ha ht
  intro ga
  have lim : Tendsto (fun j => defect (fun i => Y i (ns j) a)) atTop (𝓝 (defect c)) :=
    (ha 0).sub ((((ha 1).mul (ha 2)).add ((ha 3).mul (ha 4))).add ((ha 5).mul (ha 6)))
  apply d
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
    (ht ga (ns j)).symm))

end SectorGap

#print axioms SectorGap.simultaneous
#print axioms SectorGap.exclude_gauss
#print axioms SectorGap.diagonal
#print axioms SectorGap.diagonal_with
