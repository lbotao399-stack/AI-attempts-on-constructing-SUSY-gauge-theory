import MidpointFlow432
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral reflection positivity for `midpointComplex`

Extends `TwistedVacuum.midpoint_positive_flow` from finite sums to iterated Bochner
integrals over an arbitrary probability space `(Z, μ)` with merely bounded measurable
endcaps `L : Z → Carrier Q` (matching `TargetReconstruction.InPast.tame`, which does
not assume continuity).
-/

namespace TargetAuxiliaryPositive
open Matrix Complex MeasureTheory Filter TwistedVacuum
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-- Entrywise measurability of a matrix-valued function. -/
def MatMeas {α I : Type*} [MeasurableSpace α] (F : α → Matrix I I ℂ) : Prop :=
  ∀ i j, Measurable fun a => F a i j

section MatMeasHelpers

variable {α I : Type*} [MeasurableSpace α]

lemma matMeas_const (M : Matrix I I ℂ) : MatMeas (fun _ : α => M) :=
  fun _ _ => measurable_const

lemma matMeas_add {F G : α → Matrix I I ℂ} (hF : MatMeas F) (hG : MatMeas G) :
    MatMeas (fun a => F a + G a) :=
  fun i j => (hF i j).add (hG i j)

lemma matMeas_smul_real (c : ℝ) {F : α → Matrix I I ℂ} (hF : MatMeas F) :
    MatMeas (fun a => c • F a) :=
  fun i j => (hF i j).const_smul c

lemma matMeas_mul [Fintype I] {F G : α → Matrix I I ℂ} (hF : MatMeas F) (hG : MatMeas G) :
    MatMeas (fun a => F a * G a) := by
  intro i j
  change Measurable fun a => ∑ k : I, F a i k * G a k j
  exact Finset.measurable_sum _ fun k _ => (hF i k).mul (hG k j)

lemma matMeas_conjTranspose {F : α → Matrix I I ℂ} (hF : MatMeas F) :
    MatMeas (fun a => (F a)ᴴ) :=
  fun i j => continuous_conj.measurable.comp (hF j i)

lemma matMeas_comp {β : Type*} [MeasurableSpace β] {f : β → α} (hf : Measurable f)
    {F : α → Matrix I I ℂ} (hF : MatMeas F) :
    MatMeas (fun b => F (f b)) :=
  fun i j => (hF i j).comp hf

end MatMeasHelpers

section AbstractIntPos

variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

private lemma norm_both_le (U V : Mat I) : ‖both U V‖ ≤ ‖U‖ * ‖V‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg U) (norm_nonneg V))
  intro X
  rw [both_apply]
  have h1 : ‖U * X * Vᴴ‖ ≤ ‖U * X‖ * ‖Vᴴ‖ := norm_mul_le _ _
  have h2 : ‖U * X‖ ≤ ‖U‖ * ‖X‖ := norm_mul_le _ _
  have hV : ‖Vᴴ‖ = ‖V‖ := by
    rw [← Matrix.star_eq_conjTranspose, norm_star]
  rw [hV] at h1
  calc
    ‖U * X * Vᴴ‖ ≤ (‖U‖ * ‖X‖) * ‖V‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg V))
    _ = ‖U‖ * ‖V‖ * ‖X‖ := by ring

private lemma entry_norm_le (M : Mat I) (i j : I) : ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ I := EuclideanSpace.single j (1 : ℂ)
  have h := Matrix.l2_opNorm_mulVec M e
  have h1 : ‖M i j‖ ≤ ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ := by
    have heq : (WithLp.toLp 2 (M *ᵥ e.ofLp)) i = M i j := by
      simp [e, Matrix.mulVec, dotProduct]
    rw [← heq]
    exact PiLp.norm_apply_le _ i
  have h2 : ‖e‖ = 1 := by simp [e]
  calc
    ‖M i j‖ ≤ ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ := h1
    _ ≤ ‖M‖ * ‖e‖ := h
    _ = ‖M‖ := by rw [h2, mul_one]

private lemma integrable_of_bounded_meas {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℂ} (hm : Measurable f) (hb : ∃ C, ∀ a, ‖f a‖ ≤ C) :
    Integrable f ν := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

/-- A bounded entrywise-measurable matrix kernel `Y : Z → Z → Mat I` whose `both (L x) (L y)`
double integral is a nonnegative real for every bounded measurable endcap `L : Z → Mat I`. -/
structure IntPos (Y : Z → Z → Mat I) : Prop where
  meas : MatMeas (Function.uncurry Y)
  bdd : ∃ C, ∀ x y, ‖Y x y‖ ≤ C
  nonneg : ∀ (L : Z → Mat I) (i : I),
    MatMeas L → (∃ C, ∀ x, ‖L x‖ ≤ C) →
    ∃ r : ℝ, 0 ≤ r ∧ (∫ x, ∫ y, both (L x) (L y) (Y x y) i i ∂μ ∂μ) = (r : ℂ)

private lemma both_meas_bdd [Nonempty Z] {Y : Z → Z → Mat I} (hYm : MatMeas (Function.uncurry Y))
    (hYb : ∃ C, ∀ x y, ‖Y x y‖ ≤ C)
    {L : Z → Mat I} (hLm : MatMeas L) (hLb : ∃ C, ∀ x, ‖L x‖ ≤ C) (i : I) :
    Measurable (fun p : Z × Z => both (L p.1) (L p.2) (Y p.1 p.2) i i) ∧
    ∃ C, ∀ p : Z × Z, ‖both (L p.1) (L p.2) (Y p.1 p.2) i i‖ ≤ C := by
  obtain ⟨CY, hCY⟩ := hYb
  obtain ⟨CL, hCL⟩ := hLb
  have hCL0 : 0 ≤ CL := (norm_nonneg (L (Classical.arbitrary Z))).trans (hCL _)
  have hmat : MatMeas (fun p : Z × Z => L p.1 * Y p.1 p.2 * (L p.2)ᴴ) :=
    matMeas_mul (matMeas_mul (matMeas_comp measurable_fst hLm) hYm)
      (matMeas_conjTranspose (matMeas_comp measurable_snd hLm))
  refine ⟨hmat i i, CL * CL * CY, fun p => ?_⟩
  have h1 := entry_norm_le (both (L p.1) (L p.2) (Y p.1 p.2)) i i
  have h2 : ‖both (L p.1) (L p.2) (Y p.1 p.2)‖ ≤ ‖L p.1‖ * ‖L p.2‖ * ‖Y p.1 p.2‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_both_le _ _) (norm_nonneg _))
  have h3 : ‖L p.1‖ * ‖L p.2‖ * ‖Y p.1 p.2‖ ≤ CL * CL * CY :=
    mul_le_mul (mul_le_mul (hCL p.1) (hCL p.2) (norm_nonneg _) hCL0)
      (hCY p.1 p.2) (norm_nonneg _) (mul_nonneg hCL0 hCL0)
  exact h1.trans (h2.trans h3)

private lemma intPos_square [Nonempty Z] (U : Z → Mat I) (hUm : MatMeas U)
    (hUb : ∃ C, ∀ x, ‖U x‖ ≤ C) :
    IntPos μ (fun x y => U x * (U y)ᴴ) := by
  obtain ⟨CU, hCU⟩ := hUb
  have hCU0 : 0 ≤ CU := (norm_nonneg _).trans (hCU (Classical.arbitrary Z))
  refine ⟨matMeas_mul (matMeas_comp measurable_fst hUm)
      (matMeas_conjTranspose (matMeas_comp measurable_snd hUm)),
    ⟨CU * CU, fun x y => ?_⟩, ?_⟩
  · calc
      ‖U x * (U y)ᴴ‖ ≤ ‖U x‖ * ‖(U y)ᴴ‖ := norm_mul_le _ _
      _ = ‖U x‖ * ‖U y‖ := by rw [← Matrix.star_eq_conjTranspose, norm_star]
      _ ≤ CU * CU := mul_le_mul (hCU x) (hCU y) (norm_nonneg _) hCU0
  · intro L i hLm ⟨CL, hCL⟩
    have hCL0 : 0 ≤ CL := (norm_nonneg _).trans (hCL (Classical.arbitrary Z))
    let A : Z → Mat I := fun x => L x * U x
    have hAm : MatMeas A := matMeas_mul hLm hUm
    have hAb : ∀ x, ‖A x‖ ≤ CL * CU := fun x =>
      (norm_mul_le _ _).trans (mul_le_mul (hCL x) (hCU x) (norm_nonneg _) hCL0)
    have hA_int : ∀ k : I, Integrable (fun x => A x i k) μ := fun k =>
      integrable_of_bounded_meas (hAm i k)
        ⟨CL * CU, fun x => (entry_norm_le (A x) i k).trans (hAb x)⟩
    have hA_star_int : ∀ k : I, Integrable (fun y => star (A y i k)) μ := fun k =>
      integrable_of_bounded_meas (continuous_conj.measurable.comp (hAm i k))
        ⟨CL * CU, fun y => by
          rw [Complex.star_def, Complex.norm_conj]
          exact (entry_norm_le (A y) i k).trans (hAb y)⟩
    have hpt : ∀ x y, both (L x) (L y) (U x * (U y)ᴴ) i i =
        ∑ k : I, A x i k * star (A y i k) := by
      intro x y
      have hmul : both (L x) (L y) (U x * (U y)ᴴ) = A x * (A y)ᴴ := by
        rw [both_apply]
        simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmul, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro k _
      rfl
    simp_rw [hpt]
    have hinner : ∀ x, (∫ y, ∑ k : I, A x i k * star (A y i k) ∂μ) =
        ∑ k : I, A x i k * star (∫ y, A y i k ∂μ) := by
      intro x
      rw [integral_finsetSum _ fun k _ => (hA_star_int k).const_mul (A x i k)]
      apply Finset.sum_congr rfl; intro k _
      rw [integral_const_mul, Complex.star_def, integral_conj]
    simp_rw [hinner]
    rw [integral_finsetSum _ fun k _ => (hA_int k).mul_const _]
    have hval : (∑ k : I, ∫ x, A x i k * star (∫ y, A y i k ∂μ) ∂μ) =
        ((∑ k : I, ‖∫ x, A x i k ∂μ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl; intro k _
      rw [integral_mul_const]
      exact Complex.mul_conj' (∫ x, A x i k ∂μ)
    exact ⟨∑ k : I, ‖∫ x, A x i k ∂μ‖ ^ 2,
      Finset.sum_nonneg fun k _ => sq_nonneg _, hval⟩

omit [IsProbabilityMeasure μ] in
private lemma intPos_both [Nonempty Z] {Y : Z → Z → Mat I} (hY : IntPos μ Y)
    (R : Z → Mat I) (hRm : MatMeas R) (hRb : ∃ C, ∀ x, ‖R x‖ ≤ C) :
    IntPos μ (fun x y => both (R x) (R y) (Y x y)) := by
  obtain ⟨CY, hCY⟩ := hY.bdd
  obtain ⟨CR, hCR⟩ := hRb
  have hCR0 : 0 ≤ CR := (norm_nonneg _).trans (hCR (Classical.arbitrary Z))
  refine ⟨matMeas_mul (matMeas_mul (matMeas_comp measurable_fst hRm) hY.meas)
      (matMeas_conjTranspose (matMeas_comp measurable_snd hRm)),
    ⟨CR * CR * CY, fun x y => ?_⟩, ?_⟩
  · calc
      ‖both (R x) (R y) (Y x y)‖ ≤ ‖both (R x) (R y)‖ * ‖Y x y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖R x‖ * ‖R y‖) * ‖Y x y‖ :=
        mul_le_mul_of_nonneg_right (norm_both_le _ _) (norm_nonneg _)
      _ ≤ CR * CR * CY :=
        mul_le_mul (mul_le_mul (hCR x) (hCR y) (norm_nonneg _) hCR0)
          (hCY x y) (norm_nonneg _) (mul_nonneg hCR0 hCR0)
  · intro L i hLm ⟨CL, hCL⟩
    have hCL0 : 0 ≤ CL := (norm_nonneg _).trans (hCL (Classical.arbitrary Z))
    have hLR : MatMeas (fun x => L x * R x) := matMeas_mul hLm hRm
    have hLRb : ∃ C, ∀ x, ‖L x * R x‖ ≤ C :=
      ⟨CL * CR, fun x => (norm_mul_le _ _).trans (mul_le_mul (hCL x) (hCR x) (norm_nonneg _) hCL0)⟩
    obtain ⟨r, hr, heq⟩ := hY.nonneg (fun x => L x * R x) i hLR hLRb
    refine ⟨r, hr, ?_⟩
    simpa only [combine] using heq

private lemma intPos_add [Nonempty Z] {Y₁ Y₂ : Z → Z → Mat I} (h₁ : IntPos μ Y₁) (h₂ : IntPos μ Y₂) :
    IntPos μ (fun x y => Y₁ x y + Y₂ x y) := by
  obtain ⟨C₁, hC₁⟩ := h₁.bdd
  obtain ⟨C₂, hC₂⟩ := h₂.bdd
  refine ⟨matMeas_add h₁.meas h₂.meas,
    ⟨C₁ + C₂, fun x y => (norm_add_le _ _).trans (add_le_add (hC₁ x y) (hC₂ x y))⟩, ?_⟩
  intro L i hLm hLb
  obtain ⟨r₁, hr₁, he₁⟩ := h₁.nonneg L i hLm hLb
  obtain ⟨r₂, hr₂, he₂⟩ := h₂.nonneg L i hLm hLb
  obtain ⟨hm₁, hb₁⟩ := both_meas_bdd h₁.meas h₁.bdd hLm hLb i
  obtain ⟨hm₂, hb₂⟩ := both_meas_bdd h₂.meas h₂.bdd hLm hLb i
  let f₁ : Z × Z → ℂ := fun p => both (L p.1) (L p.2) (Y₁ p.1 p.2) i i
  let f₂ : Z × Z → ℂ := fun p => both (L p.1) (L p.2) (Y₂ p.1 p.2) i i
  have hint₁ : Integrable f₁ (μ.prod μ) := integrable_of_bounded_meas hm₁ hb₁
  have hint₂ : Integrable f₂ (μ.prod μ) := integrable_of_bounded_meas hm₂ hb₂
  refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_⟩
  have hsplit : (∫ x, ∫ y, both (L x) (L y) (Y₁ x y + Y₂ x y) i i ∂μ ∂μ) =
      (∫ x, ∫ y, f₁ (x, y) ∂μ ∂μ) + (∫ x, ∫ y, f₂ (x, y) ∂μ ∂μ) := by
    have hfun : ∀ x y, both (L x) (L y) (Y₁ x y + Y₂ x y) i i = f₁ (x, y) + f₂ (x, y) := by
      intro x y
      simp only [f₁, f₂, map_add, Matrix.add_apply]
    simp_rw [hfun]
    rw [← integral_prod (fun p => f₁ p + f₂ p) (hint₁.add hint₂), integral_add hint₁ hint₂,
      integral_prod f₁ hint₁, integral_prod f₂ hint₂]
  rw [hsplit, he₁, he₂]
  push_cast
  rfl

omit [IsProbabilityMeasure μ] in
private lemma intPos_scale {Y : Z → Z → Mat I} (hY : IntPos μ Y) {a : ℝ} (ha : 0 ≤ a) :
    IntPos μ (fun x y => a • Y x y) := by
  obtain ⟨CY, hCY⟩ := hY.bdd
  refine ⟨matMeas_smul_real a hY.meas, ⟨a * CY, fun x y => by
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hCY x y) ha⟩, ?_⟩
  intro L i hLm hLb
  obtain ⟨r, hr, heq⟩ := hY.nonneg L i hLm hLb
  refine ⟨a * r, mul_nonneg ha hr, ?_⟩
  have hsc : ∀ x y, both (L x) (L y) (a • Y x y) i i = (a : ℂ) * both (L x) (L y) (Y x y) i i := by
    intro x y
    rw [map_smul, Matrix.smul_apply, Complex.real_smul]
  simp_rw [hsc, integral_const_mul]
  rw [heq]
  push_cast
  rfl

omit [IsProbabilityMeasure μ] in
private lemma intPos_zero : IntPos μ (fun _ _ : Z => (0 : Mat I)) :=
  ⟨matMeas_const 0, ⟨0, fun _ _ => by simp⟩, fun _ _ _ _ => ⟨0, le_rfl, by simp⟩⟩

private lemma intPos_sum [Nonempty Z] {κ : Type*} (s : Finset κ) (Y : κ → Z → Z → Mat I)
    (h : ∀ k ∈ s, IntPos μ (Y k)) : IntPos μ (fun x y => ∑ k ∈ s, Y k x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intPos_zero μ
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact intPos_add μ (h a (Finset.mem_insert_self a t))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma intPos_layer [Nonempty Z] (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ)
    (hAm : MatMeas A) (hAb : ∃ C, ∀ x, ‖A x‖ ≤ C)
    (hDm : ∀ j, MatMeas (D j)) (hDb : ∀ j, ∃ C, ∀ x, ‖D j x‖ ≤ C)
    {Y : Z → Z → Mat I} (hY : IntPos μ Y) :
    IntPos μ (fun x y => layer A D n x y (Y x y)) := by
  simp_rw [layer_value]
  have h1m : MatMeas (fun x => (1 : Mat I) + (n : ℝ)⁻¹ • A x) :=
    matMeas_add (matMeas_const 1) (matMeas_smul_real _ hAm)
  obtain ⟨CA, hCA⟩ := hAb
  have h1b : ∃ C, ∀ x, ‖(1 : Mat I) + (n : ℝ)⁻¹ • A x‖ ≤ C :=
    ⟨‖(1 : Mat I)‖ + (n : ℝ)⁻¹ * CA, fun x =>
      (norm_add_le _ _).trans (add_le_add le_rfl (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hCA x) (by positivity)))⟩
  exact intPos_add μ (intPos_both μ hY _ h1m h1b)
    (intPos_scale μ (intPos_sum μ Finset.univ (fun j x y => both (D j x) (D j y) (Y x y))
      (fun j _ => intPos_both μ hY (D j) (hDm j) (hDb j))) (by positivity))

private lemma intPos_iterated [Nonempty Z] (A : Z → Mat I) (D : J → Z → Mat I) (n m : ℕ)
    (hAm : MatMeas A) (hAb : ∃ C, ∀ x, ‖A x‖ ≤ C)
    (hDm : ∀ j, MatMeas (D j)) (hDb : ∀ j, ∃ C, ∀ x, ‖D j x‖ ≤ C)
    {Y : Z → Z → Mat I} (hY : IntPos μ Y) :
    IntPos μ (fun x y => (layer A D n x y ^ m) (Y x y)) := by
  induction m with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hY
  | succ m ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    exact intPos_layer μ A D n hAm hAb hDm hDb ih

omit [MeasurableSpace Z] in
set_option maxHeartbeats 800000 in
private lemma layer_pow_norm_le {CA CD : ℝ} (hCA0 : 0 ≤ CA) (hCD0 : 0 ≤ CD)
    (A : Z → Mat I) (D : J → Z → Mat I)
    (hCA : ∀ x, ‖A x‖ ≤ CA) (hCD : ∀ j x, ‖D j x‖ ≤ CD)
    (n : ℕ) (hn : 1 ≤ n) (x y : Z) :
    ‖layer A D n x y ^ n‖ ≤
      Real.exp (2 * CA * ‖(1 : Mat I)‖ + (Fintype.card J : ℝ) * (CD * CD) + CA * CA) := by
  let M : ℝ := 2 * CA * ‖(1 : Mat I)‖ + (Fintype.card J : ℝ) * (CD * CD) + CA * CA
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hn_pos]; exact_mod_cast hn
  have hgen : ‖generator A D x y‖ ≤ 2 * CA * ‖(1 : Mat I)‖ + (Fintype.card J : ℝ) * (CD * CD) := by
    unfold generator
    have h1 : ‖both (A x) (1 : Mat I)‖ ≤ CA * ‖(1 : Mat I)‖ :=
      (norm_both_le (A x) 1).trans (mul_le_mul_of_nonneg_right (hCA x) (norm_nonneg (1 : Mat I)))
    have h2 : ‖both (1 : Mat I) (A y)‖ ≤ ‖(1 : Mat I)‖ * CA :=
      (norm_both_le 1 (A y)).trans (mul_le_mul_of_nonneg_left (hCA y) (norm_nonneg (1 : Mat I)))
    have h3 : ‖∑ j : J, both (D j x) (D j y)‖ ≤ (Fintype.card J : ℝ) * (CD * CD) := by
      have h3a : ‖∑ j : J, both (D j x) (D j y)‖ ≤ ∑ j : J, ‖both (D j x) (D j y)‖ :=
        norm_sum_le Finset.univ (fun j => both (D j x) (D j y))
      have h3b : ∑ j : J, ‖both (D j x) (D j y)‖ ≤ ∑ _j : J, CD * CD :=
        Finset.sum_le_sum fun j _ =>
          (norm_both_le (D j x) (D j y)).trans (mul_le_mul (hCD j x) (hCD j y) (norm_nonneg _) hCD0)
      have h3c : (∑ _j : J, CD * CD) = (Fintype.card J : ℝ) * (CD * CD) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      exact h3a.trans (h3b.trans h3c.le)
    have htri : ‖both (A x) 1 + both 1 (A y) + ∑ j : J, both (D j x) (D j y)‖ ≤
        ‖both (A x) 1‖ + ‖both 1 (A y)‖ + ‖∑ j : J, both (D j x) (D j y)‖ :=
      (norm_add_le (both (A x) 1 + both 1 (A y)) _).trans
        (add_le_add_left (norm_add_le (both (A x) 1) (both 1 (A y))) _ |> fun h => by linarith)
    linarith
  have hcorr : ‖both (A x) (A y)‖ ≤ CA * CA :=
    (norm_both_le (A x) (A y)).trans (mul_le_mul (hCA x) (hCA y) (norm_nonneg _) hCA0)
  have hstep : ‖layer A D n x y‖ ≤ Real.exp (M / n) := by
    apply le_trans _ (Real.add_one_le_exp (M / n))
    unfold layer corrected
    have h1 : ‖(1 : Map I)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => by simp)
    have h2 : ‖(n : ℝ)⁻¹ • (generator A D x y + (n : ℝ)⁻¹ • both (A x) (A y))‖ ≤ M / n := by
      have hsm1 : ‖(n : ℝ)⁻¹ • (generator A D x y + (n : ℝ)⁻¹ • both (A x) (A y))‖ ≤
          ‖(n : ℝ)⁻¹‖ * ‖generator A D x y + (n : ℝ)⁻¹ • both (A x) (A y)‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
      rw [Real.norm_of_nonneg hinv0] at hsm1
      refine hsm1.trans ?_
      rw [div_eq_mul_inv, mul_comm M]
      apply mul_le_mul_of_nonneg_left _ hinv0
      have h3 : ‖(n : ℝ)⁻¹ • both (A x) (A y)‖ ≤ CA * CA := by
        have hsm2 : ‖(n : ℝ)⁻¹ • both (A x) (A y)‖ ≤ ‖(n : ℝ)⁻¹‖ * ‖both (A x) (A y)‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
        rw [Real.norm_of_nonneg hinv0] at hsm2
        calc
          ‖(n : ℝ)⁻¹ • both (A x) (A y)‖ ≤ (n : ℝ)⁻¹ * ‖both (A x) (A y)‖ := hsm2
          _ ≤ 1 * (CA * CA) :=
            mul_le_mul hinv_le hcorr (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
          _ = CA * CA := one_mul _
      have hadd := ContinuousLinearMap.opNorm_add_le (generator A D x y) ((n : ℝ)⁻¹ • both (A x) (A y))
      linarith
    have hadd1 := ContinuousLinearMap.opNorm_add_le (1 : Map I)
      ((n : ℝ)⁻¹ • (generator A D x y + (n : ℝ)⁻¹ • both (A x) (A y)))
    linarith
  have hpow : ∀ (T : Map I) (k : ℕ), 1 ≤ k → ‖T ^ k‖ ≤ ‖T‖ ^ k := by
    intro T k hk
    cases k with
    | zero => omega
    | succ k =>
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ih (Nat.succ_pos k)) (ContinuousLinearMap.opNorm_nonneg _))
  calc
    ‖layer A D n x y ^ n‖ ≤ ‖layer A D n x y‖ ^ n := hpow _ n hn
    _ ≤ (Real.exp (M / n)) ^ n :=
      pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hstep n
    _ = Real.exp (n * (M / n)) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp M := by rw [mul_div_cancel₀ _ hn_pos.ne']

/-- **Integral reflection positivity for `exponential (generator A D x y)`** on an
arbitrary nonempty probability space `(Z, μ)` with bounded measurable inputs. -/
theorem integral_positive_flow [Nonempty I] [Nonempty Z] (A : Z → Mat I) (D : J → Z → Mat I)
    (U L : Z → Mat I) (i : I)
    (hAm : MatMeas A) (hAb : ∃ C, ∀ x, ‖A x‖ ≤ C)
    (hDm : ∀ j, MatMeas (D j)) (hDb : ∀ j, ∃ C, ∀ x, ‖D j x‖ ≤ C)
    (hUm : MatMeas U) (hUb : ∃ C, ∀ x, ‖U x‖ ≤ C)
    (hLm : MatMeas L) (hLb : ∃ C, ∀ x, ‖L x‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ x, ∫ y, both (L x) (L y) (exponential (generator A D x y) (U x * (U y)ᴴ)) i i ∂μ ∂μ) =
        (r : ℂ) := by
  obtain ⟨CA, hCA⟩ := hAb
  have hCA0 : 0 ≤ CA := (norm_nonneg _).trans (hCA (Classical.arbitrary Z))
  have hDb' : ∃ CD : ℝ, 0 ≤ CD ∧ ∀ j x, ‖D j x‖ ≤ CD := by
    choose C hC using hDb
    refine ⟨∑ j : J, max (C j) 0, Finset.sum_nonneg fun j _ => le_max_right _ _, fun j x => ?_⟩
    exact (hC j x).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_right (C k) 0) (Finset.mem_univ j)))
  obtain ⟨CD, hCD0, hCD⟩ := hDb'
  obtain ⟨CU, hCU⟩ := hUb
  have hCU0 : 0 ≤ CU := (norm_nonneg _).trans (hCU (Classical.arbitrary Z))
  obtain ⟨CL, hCL⟩ := hLb
  have hCL0 : 0 ≤ CL := (norm_nonneg _).trans (hCL (Classical.arbitrary Z))
  let M : ℝ := 2 * CA * ‖(1 : Mat I)‖ + (Fintype.card J : ℝ) * (CD * CD) + CA * CA
  let F : ℕ → Z × Z → ℂ := fun n p =>
    both (L p.1) (L p.2) ((layer A D (n + 1) p.1 p.2 ^ (n + 1)) (U p.1 * (U p.2)ᴴ)) i i
  let F_lim : Z × Z → ℂ := fun p =>
    both (L p.1) (L p.2) (exponential (generator A D p.1 p.2) (U p.1 * (U p.2)ᴴ)) i i
  have hsq : IntPos μ (fun x y => U x * (U y)ᴴ) := intPos_square μ U hUm ⟨CU, hCU⟩
  have hpos_n : ∀ n : ℕ, ∃ r : ℝ, 0 ≤ r ∧ (∫ p, F n p ∂(μ.prod μ)) = (r : ℂ) := by
    intro n
    have hit := intPos_iterated μ A D (n + 1) (n + 1) hAm ⟨CA, hCA⟩ hDm
      (fun j => ⟨CD, hCD j⟩) hsq
    obtain ⟨r, hr, heq⟩ := hit.nonneg L i hLm ⟨CL, hCL⟩
    obtain ⟨hm, hb⟩ := both_meas_bdd hit.meas hit.bdd hLm ⟨CL, hCL⟩ i
    refine ⟨r, hr, ?_⟩
    rw [integral_prod _ (integrable_of_bounded_meas hm hb)]
    exact heq
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (μ.prod μ) := by
    intro n
    have hit := intPos_iterated μ A D (n + 1) (n + 1) hAm ⟨CA, hCA⟩ hDm
      (fun j => ⟨CD, hCD j⟩) hsq
    exact (both_meas_bdd hit.meas hit.bdd hLm ⟨CL, hCL⟩ i).1.aestronglyMeasurable
  let B : ℝ := CL * CL * Real.exp M * (CU * CU)
  have hF_pt_bdd : ∀ n p, ‖F n p‖ ≤ B := by
    intro n ⟨x, y⟩
    have h1 := entry_norm_le
      (both (L x) (L y) ((layer A D (n + 1) x y ^ (n + 1)) (U x * (U y)ᴴ))) i i
    have h2 : ‖both (L x) (L y) ((layer A D (n + 1) x y ^ (n + 1)) (U x * (U y)ᴴ))‖ ≤
        (CL * CL) * ‖(layer A D (n + 1) x y ^ (n + 1)) (U x * (U y)ᴴ)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          ((norm_both_le _ _).trans (mul_le_mul (hCL x) (hCL y) (norm_nonneg _) hCL0))
          (norm_nonneg _))
    have hUxy : ‖U x * (U y)ᴴ‖ ≤ CU * CU :=
      (norm_mul_le _ _).trans (by
        rw [← Matrix.star_eq_conjTranspose, norm_star]
        exact mul_le_mul (hCU x) (hCU y) (norm_nonneg _) hCU0)
    have h3 : ‖(layer A D (n + 1) x y ^ (n + 1)) (U x * (U y)ᴴ)‖ ≤ Real.exp M * (CU * CU) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (layer_pow_norm_le hCA0 hCD0 A D hCA hCD (n + 1) (Nat.succ_pos n) x y) hUxy
          (norm_nonneg _) (Real.exp_pos M).le)
    calc
      ‖F n (x, y)‖ ≤ (CL * CL) * (Real.exp M * (CU * CU)) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hCL0 hCL0)))
      _ = B := by ring
  have hF_bdd : ∀ n, ∀ᵐ p ∂(μ.prod μ), ‖F n p‖ ≤ B := fun n => ae_of_all _ (hF_pt_bdd n)
  have hF_lim : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun n => F n p) atTop (𝓝 (F_lim p)) := by
    refine ae_of_all _ fun ⟨x, y⟩ => ?_
    have hlim_op : Tendsto (fun n => layer A D (n + 1) x y ^ (n + 1)) atTop
        (𝓝 (exponential (generator A D x y))) :=
      (exponential_limit (generator A D x y) (both (A x) (A y))).comp
        (tendsto_add_atTop_nat 1)
    have hlim_mat : Tendsto (fun n => (layer A D (n + 1) x y ^ (n + 1)) (U x * (U y)ᴴ)) atTop
        (𝓝 (exponential (generator A D x y) (U x * (U y)ᴴ))) :=
      ((ContinuousLinearMap.apply ℝ (Mat I) (U x * (U y)ᴴ)).continuous.tendsto _).comp hlim_op
    have hc : Continuous (fun X : Mat I => both (L x) (L y) X i i) := by
      simp only [both_apply]; fun_prop
    exact (hc.tendsto _).comp hlim_mat
  have htend : Tendsto (fun n => ∫ p, F n p ∂(μ.prod μ)) atTop (𝓝 (∫ p, F_lim p ∂(μ.prod μ))) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) hF_meas (integrable_const B) hF_bdd hF_lim
  have hF_lim_int : Integrable F_lim (μ.prod μ) := by
    refine Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim) B ?_
    filter_upwards [hF_lim] with p hp
    exact le_of_tendsto hp.norm (Eventually.of_forall fun n => hF_pt_bdd n p)
  have hC : IsClosed ((fun r : ℝ => (r : ℂ)) '' Set.Ici 0) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have hmem : (∫ p, F_lim p ∂(μ.prod μ)) ∈ (fun r : ℝ => (r : ℂ)) '' Set.Ici 0 :=
    hC.mem_of_tendsto htend (Eventually.of_forall fun n => by
      obtain ⟨r, hr, heq⟩ := hpos_n n
      exact ⟨r, hr, heq.symm⟩)
  obtain ⟨r, hr, heq⟩ := hmem
  refine ⟨r, hr, ?_⟩
  rw [← integral_prod _ hF_lim_int]
  exact heq.symm

end AbstractIntPos

section MidpointIntPos

variable {Q J Z : Type} [Fintype Q] [DecidableEq Q] [Fintype J]
variable [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

/-- **Integral reflection positivity for `midpointComplex`** with bounded entrywise-measurable
half-Hamiltonian `H`, boundary vectors `v`, and endcaps `U`, `L`. -/
theorem integral_midpointComplex_nonneg [Nonempty Z] {u : ℝ} (hu : 0 ≤ u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y, Matrix.trace (H y) = 0) (hh : ∀ y, star (H y) = H y)
    (U L : Z → Carrier Q) (i : State Q)
    (hHm : MatMeas H) (hHb : ∃ C, ∀ x, ‖H x‖ ≤ C)
    (hvm : ∀ j q, Measurable (fun x => v x j q)) (hvb : ∀ j, ∃ C, ∀ x, ‖v x j‖ ≤ C)
    (hUm : MatMeas U) (hUb : ∃ C, ∀ x, ‖U x‖ ≤ C)
    (hLm : MatMeas L) (hLb : ∃ C, ∀ x, ‖L x‖ ≤ C) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∫ x, ∫ y, midpointComplex r H v u U L i (fun _ => 1) x y ∂μ ∂μ) = (c : ℂ) := by
  have hEq : ∀ x y, midpointComplex r H v u U L i (fun _ => 1) x y =
      both (L x) (L y) (exponential (generator (localDrift H u) (scatterXY v u) x y)
        (U x * (U y)ᴴ)) i i := by
    intro x y
    unfold midpointComplex
    rw [scatterHeatXY hu r H v _ x y (ht y) (hh y)]
    have hds : doubledSign (fun _ : J => (1 : ℝ)) = fun _ => 1 := rfl
    rw [hds, signed_one_eq]
  simp_rw [hEq]
  have hAm : MatMeas (localDrift H u) := by
    intro s t
    unfold localDrift many
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.real_smul]
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ =>
      (hHm p q).mul measurable_const
  have hAb : ∃ C, ∀ x, ‖localDrift H u x‖ ≤ C := by
    obtain ⟨CH, hCH⟩ := hHb
    let Lmany : Mat Q →ₗ[ℂ] Carrier Q :=
      { toFun := many
        map_add' := fun M₁ M₂ => by
          unfold many
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c M => by
          unfold many
          simp [smul_smul, Finset.smul_sum] }
    let f : Mat Q →L[ℂ] Carrier Q := Lmany.toContinuousLinearMap
    refine ⟨|u| * (‖f‖ * CH), fun x => ?_⟩
    unfold localDrift
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((f.le_opNorm (H x)).trans (mul_le_mul_of_nonneg_left (hCH x) (norm_nonneg f)))
      (abs_nonneg u)
  have hDm : ∀ l : Bool × J, MatMeas (scatterXY v u l) := by
    intro ⟨b, j⟩ s t
    unfold scatterXY emit
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.real_smul]
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun q _ => by
      cases b
      · exact (continuous_conj.measurable.comp (hvm j q)).mul measurable_const
      · exact (hvm j q).mul measurable_const
  have hDb : ∀ l : Bool × J, ∃ C, ∀ x, ‖scatterXY v u l x‖ ≤ C := by
    intro ⟨b, j⟩
    obtain ⟨Cv, hCv⟩ := hvb j
    have hemit_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : Q → ℂ, ‖emit b w‖ ≤ K * ‖w‖ := by
      refine ⟨∑ q : Q, ‖act b q‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun w => ?_⟩
      unfold emit
      calc
        ‖∑ q : Q, component b (w q) • act b q‖
            ≤ ∑ q : Q, ‖component b (w q) • act b q‖ := norm_sum_le _ _
        _ = ∑ q : Q, ‖w q‖ * ‖act b q‖ := by
          apply Finset.sum_congr rfl; intro q _
          rw [norm_smul]
          cases b <;> simp [component]
        _ ≤ ∑ q : Q, ‖w‖ * ‖act b q‖ :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm w q) (norm_nonneg _)
        _ = (∑ q : Q, ‖act b q‖) * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]
    obtain ⟨K, hK0, hK⟩ := hemit_bdd
    refine ⟨Real.sqrt u * (K * Cv), fun x => ?_⟩
    unfold scatterXY
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
    exact mul_le_mul_of_nonneg_left ((hK (v x j)).trans (mul_le_mul_of_nonneg_left (hCv x) hK0))
      (Real.sqrt_nonneg u)
  exact integral_positive_flow μ (localDrift H u) (scatterXY v u) U L i hAm hAb hDm hDb hUm hUb hLm hLb

end MidpointIntPos

end
end TargetAuxiliaryPositive
