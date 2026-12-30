import YM.Hilbert.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The OS translation consumer for canonical completed halfwords

This file does not define the physical word carrier or its correlations. `W` is
an explicit port for the canonical contact-completed positive-half words; the
caller must supply their actual translations and reflected kernel. In particular
none of the hypotheses are an operator contraction or spectral assertion.

Imported Kolmogorov completion: November donor, revision
986dd35e0c0c930b90b0cd5886fb066ff7126be0. The doubling argument is the mathematical
one used in its OS Flow/Dynamics and in Operators §1; implementation below is a
separate interface-level proof. No donor source is reproduced in this packet.
-/
set_option autoImplicit false
noncomputable section

namespace Paper.CanonicalOS
open Set Filter
open scoped Topology NNReal InnerProductSpace ComplexOrder

/-- Source obligations on the *same* reflected correlation kernel. The bound is
pointwise in the word, global in forward time. A polynomially growing profile
is not the bounded-orbit input of this proof; a separate dyadic-power argument
could treat weaker growth hypotheses. Its source is Limits §5, invoked
explicitly in Operators §1. -/
structure TranslationInput (W V : Type) [AddCommGroup V] [TopologicalSpace V]
    (K : W → W → ℂ) where
  timeShift : ℝ≥0 → W → W
  spaceShift : V → W → W
  time_zero : ∀ w, timeShift 0 w = w
  time_add : ∀ s t w, timeShift (s+t) w = timeShift s (timeShift t w)
  space_zero : ∀ w, spaceShift 0 w = w
  space_add : ∀ s t w, spaceShift (s+t) w = spaceShift s (spaceShift t w)
  commute : ∀ t v w, timeShift t (spaceShift v w) = spaceShift v (timeShift t w)
  time_balance : ∀ s t x y, K (timeShift s x) (timeShift t y) = K x (timeShift (s+t) y)
  space_invariant : ∀ v x y, K (spaceShift v x) (spaceShift v y) = K x y
  diagonal_bound : ∀ w, ∃ B : ℝ, ∀ t, ‖K w (timeShift t w)‖ ≤ B
  time_correlation_continuous : ∀ x y, Continuous (fun t => K x (timeShift t y))
  space_correlation_continuous : ∀ x y, Continuous (fun v => K x (spaceShift v y))

variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W → W → ℂ}

/-- Finite linear combinations preserve an equality of mixed Gram entries. -/
lemma lift_inner {H : YM.Hilbert} (p q r s : W → H)
    (h : ∀ x y, inner ℂ (p x) (q y) = inner ℂ (r x) (s y))
    (f g : W →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ p f) (Finsupp.linearCombination ℂ q g) =
      inner ℂ (Finsupp.linearCombination ℂ r f) (Finsupp.linearCombination ℂ s g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp only [map_add, inner_add_left, hf₁, hf₂]
  | single x c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ => simp only [map_add, inner_add_right, hg₁, hg₂]
    | single y d => simp only [Finsupp.linearCombination_single, inner_smul_left,
        inner_smul_right, h]

/-- Scalar doubling closes at the supremum of the orbit. This is the bounded-
orbit form of the repeated-doubling argument, and requires no spectral theorem. -/
lemma bounded_doubling {I : Type} [Nonempty I] (d : I → ℝ) (A : ℝ)
    (hn : ∀ i, 0 ≤ d i) (hA : 0 ≤ A) (hb : BddAbove (range d))
    (hd : ∀ i, ∃ j, d i ^ 2 ≤ A * d j) : ∀ i, d i ≤ A := by
  let M := sSup (range d)
  have hle (i) : d i ≤ M := le_csSup hb (mem_range_self i)
  have Mnonneg : 0 ≤ M := (hn (Classical.choice inferInstance)).trans (hle _)
  have hM : M ≤ Real.sqrt (A * M) := by
    apply csSup_le (range_nonempty d)
    rintro z ⟨i, rfl⟩
    apply (Real.le_sqrt (hn i) (mul_nonneg hA Mnonneg)).2
    obtain ⟨j, hj⟩ := hd i
    exact hj.trans (mul_le_mul_of_nonneg_left (hle j) hA)
  have hs : M^2 ≤ A*M := by
    have := (sq_le_sq₀ Mnonneg (Real.sqrt_nonneg (A*M))).2 hM
    simpa only [Real.sq_sqrt (mul_nonneg hA Mnonneg)] using this
  have : M ≤ A := by nlinarith
  exact fun i => (hle i).trans this

variable (S : YM.Kernel.Gram K) (P : TranslationInput W V K)

def timeLift (t : ℝ≥0) : (W →₀ ℂ) →ₗ[ℂ] S.H :=
  Finsupp.linearCombination ℂ (S.plant ∘ P.timeShift t)

def spaceLift (v : V) : (W →₀ ℂ) →ₗ[ℂ] S.H :=
  Finsupp.linearCombination ℂ (S.plant ∘ P.spaceShift v)

lemma timeLift_pair (s t : ℝ≥0) (f g : W →₀ ℂ) :
    inner ℂ (timeLift S P s f) (timeLift S P t g) =
      inner ℂ (S.stems f) (timeLift S P (s+t) g) :=
  lift_inner _ _ _ _ (fun x y => by simp only [Function.comp_apply, S.measure,
    P.time_balance]) f g

lemma spaceLift_pair (v : V) (f g : W →₀ ℂ) :
    inner ℂ (spaceLift S P v f) (spaceLift S P v g) =
      inner ℂ (S.stems f) (S.stems g) :=
  lift_inner _ _ _ _ (fun x y => by simp only [Function.comp_apply, S.measure,
    P.space_invariant]) f g

lemma norm_square (x : S.H) : ‖x‖^2 = ‖inner ℂ x x‖ := by
  rw [inner_self_eq_norm_sq_to_K]
  simp

/-- Finite-word boundedness is derived from source diagonal correlations, not
postulated as a Hilbert norm bound. Coefficients may have arbitrary parity. -/
lemma timeLift_bounded (f : W →₀ ℂ) : ∃ B : ℝ, ∀ t, ‖timeLift S P t f‖ ≤ B := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [timeLift]⟩
  | add f g hf hg =>
    obtain ⟨B, hB⟩ := hf
    obtain ⟨C, hC⟩ := hg
    refine ⟨B+C, fun t => ?_⟩
    exact (show ‖timeLift S P t (f+g)‖ ≤ ‖timeLift S P t f‖ + ‖timeLift S P t g‖ by
      rw [map_add]; exact norm_add_le _ _).trans (add_le_add (hB t) (hC t))
  | single w c =>
    obtain ⟨B, hB⟩ := P.diagonal_bound w
    have hs (t : ℝ≥0) : ‖S.plant (P.timeShift t w)‖^2 ≤ B := by
      rw [norm_square S, S.measure, P.time_balance]
      exact hB (t+t)
    have hb : 0 ≤ B := (sq_nonneg _).trans (hs 0)
    refine ⟨‖c‖*Real.sqrt B, fun t => ?_⟩
    simp only [timeLift, Finsupp.linearCombination_single, norm_smul, Function.comp_apply]
    exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (norm_nonneg _) hb).2 (hs t)) (norm_nonneg c)

/-- The nontrivial OS contraction, obtained before quotient extension. -/
theorem timeLift_contract (t : ℝ≥0) (f : W →₀ ℂ) :
    ‖timeLift S P t f‖ ≤ ‖S.stems f‖ := by
  apply bounded_doubling (fun s => ‖timeLift S P s f‖) ‖S.stems f‖
    (fun _ => norm_nonneg _) (norm_nonneg _) _ _ t
  · obtain ⟨B, hB⟩ := timeLift_bounded S P f
    exact ⟨B, by rintro _ ⟨s, rfl⟩; exact hB s⟩
  · intro s
    refine ⟨s+s, ?_⟩
    rw [norm_square S, timeLift_pair S P]
    exact norm_inner_le_norm _ _

lemma spaceLift_isometry (v : V) (f : W →₀ ℂ) :
    ‖spaceLift S P v f‖ = ‖S.stems f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_square S, norm_square S, spaceLift_pair S P]

/-- `by_bound` simultaneously respects all null relations and completes the map. -/
theorem time_extension (t : ℝ≥0) :
    ∃ E : S.H →L[ℂ] S.H, ‖E‖ ≤ 1 ∧ ∀ w, E (S.plant w) = S.plant (P.timeShift t w) :=
  S.by_bound _ 1 zero_le_one (by
    intro f
    simpa only [one_mul, timeLift, Function.comp_def] using timeLift_contract S P t f)

theorem space_extension (v : V) :
    ∃ U : S.H →L[ℂ] S.H, ‖U‖ ≤ 1 ∧ ∀ w, U (S.plant w) = S.plant (P.spaceShift v w) :=
  S.by_bound _ 1 zero_le_one (by
    intro f
    simpa only [one_mul, spaceLift, Function.comp_def] using (spaceLift_isometry S P v f).le)

/-- Weak mixed coefficients plus the diagonal recover norm continuity, without
assuming an operator-norm topology for translations. -/
lemma continuous_of_gram {Y : Type*} [TopologicalSpace Y] {H : YM.Hilbert}
    (f : Y → H) (hdiag : Continuous (fun y => inner ℂ (f y) (f y)))
    (hmix : ∀ x, Continuous (fun y => inner ℂ (f x) (f y))) : Continuous f := by
  apply continuous_iff_continuousAt.2
  intro x
  have hright : Continuous (fun y => inner ℂ (f y) (f x)) := by
    convert (hmix x).star using 1
    ext y
    exact (inner_conj_symm _ _).symm
  have hdiff : Continuous (fun y => dist (f y) (f x)) := by
    simp_rw [dist_eq_norm, @norm_eq_sqrt_re_inner ℂ, inner_sub_left, inner_sub_right]
    exact Real.continuous_sqrt.comp
      (Complex.continuous_re.comp ((hdiag.sub hright).sub ((hmix x).sub continuous_const)))
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa using (hdiff.continuousAt (x := x)).tendsto)

lemma time_plants_continuous (w : W) : Continuous (fun t => S.plant (P.timeShift t w)) := by
  apply continuous_of_gram
  · simp only [S.measure, P.time_balance]
    exact (P.time_correlation_continuous w w).comp (continuous_id.add continuous_id)
  · intro s
    simp only [S.measure, P.time_balance]
    exact (P.time_correlation_continuous w w).comp (continuous_const.add continuous_id)

lemma space_plants_continuous (w : W) : Continuous (fun v => S.plant (P.spaceShift v w)) := by
  apply continuous_of_gram
  · simp only [S.measure, P.space_invariant]
    exact continuous_const
  · intro v
    simp only [S.measure]
    exact P.space_correlation_continuous (P.spaceShift v w) w

/-- Uniform contractions and continuity on the canonical dense word span imply
strong continuity on its Hilbert completion. -/
lemma strong_from_plants {Y : Type*} [TopologicalSpace Y]
    (A : Y → S.H →L[ℂ] S.H) (hn : ∀ y, ‖A y‖ ≤ 1)
    (hc : ∀ w, Continuous (fun y => A y (S.plant w))) :
    ∀ v, Continuous (fun y => A y v) := by
  have span_cont (f : W →₀ ℂ) : Continuous (fun y => A y (S.stems f)) := by
    induction f using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using (continuous_const : Continuous (fun _ : Y => (0 : S.H)))
    | add f g hf hg =>
      simp_rw [map_add]
      exact hf.add hg
    | single w c =>
      simp_rw [YM.Kernel.Gram.stems, Finsupp.linearCombination_single, map_smul]
      exact continuous_const.smul (hc w)
  have lip (y : Y) (u v : S.H) : dist (A y u) (A y v) ≤ dist u v := by
    simp only [dist_eq_norm, ← map_sub]
    exact ((A y).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn y))
  intro v
  apply continuous_iff_continuousAt.2
  intro y
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨u, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 (S.whole v) (ε/3) (by positivity)
  have near := Metric.tendsto_nhds.1 ((span_cont f).continuousAt (x := y)).tendsto (ε/3) (by positivity)
  filter_upwards [near] with z hz
  have hleft := (lip z v (S.stems f)).trans_lt hf
  have hright : dist (A y (S.stems f)) (A y v) < ε/3 := by
    rw [dist_comm]
    exact (lip y v (S.stems f)).trans_lt hf
  have htri := dist_triangle (A z v) (A z (S.stems f)) (A y v)
  have htri' := dist_triangle (A z (S.stems f)) (A y (S.stems f)) (A y v)
  linarith

/-- What Step19(a)'s bounded translation construction actually supplies.
Positive means the quadratic form of each *bounded* E(t) is nonnegative. No
unbounded generator, spectral measure, forward cone, or Poincare group is here. -/
structure TranslationFlow where
  E : ℝ≥0 → S.H →L[ℂ] S.H
  U : V → S.H →L[ℂ] S.H
  time_on_word : ∀ t w, E t (S.plant w) = S.plant (P.timeShift t w)
  space_on_word : ∀ v w, U v (S.plant w) = S.plant (P.spaceShift v w)
  time_zero : E 0 = ContinuousLinearMap.id ℂ S.H
  time_add : ∀ s t, E (s+t) = (E s).comp (E t)
  time_norm : ∀ t, ‖E t‖ ≤ 1
  time_adjoint : ∀ t, (E t).adjoint = E t
  time_positive : ∀ t x, 0 ≤ (inner ℂ x (E t x)).re
  space_zero : U 0 = ContinuousLinearMap.id ℂ S.H
  space_add : ∀ u v, U (u+v) = (U u).comp (U v)
  space_inverse : ∀ v, (U (-v)).comp (U v) = ContinuousLinearMap.id ℂ S.H
  space_norm_preserving : ∀ v x, ‖U v x‖ = ‖x‖
  commute : ∀ t v, (E t).comp (U v) = (U v).comp (E t)
  time_strong : ∀ x, Continuous (fun t => E t x)
  space_strong : ∀ x, Continuous (fun v => U v x)

theorem realize_translations : Nonempty (TranslationFlow S P) := by
  choose E hEn hE using time_extension S P
  choose U hUn hU using space_extension S P
  have e0 : E 0 = ContinuousLinearMap.id ℂ S.H := by
    apply S.by_bud
    intro w
    simp only [hE, P.time_zero, ContinuousLinearMap.id_apply]
  have eadd (s t) : E (s+t) = (E s).comp (E t) := by
    apply S.by_bud
    intro w
    simp only [hE, ContinuousLinearMap.comp_apply, P.time_add]
  have esa (t) : (E t).adjoint = E t := by
    apply S.by_bud
    intro w
    apply S.whole.eq_of_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_left]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, inner_add_right, hf, hg]
    | single z c =>
      have h := P.time_balance t 0 w z
      simp only [P.time_zero, add_zero] at h
      simp only [YM.Kernel.Gram.stems, Finsupp.linearCombination_single,
        map_smul, hE, inner_smul_right, S.measure, h]
  have epos (t) (x : S.H) : 0 ≤ (inner ℂ x (E t x)).re := by
    have he : E t = (E (t/2)).comp (E (t/2)) := by
      simpa only [add_halves] using eadd (t/2) (t/2)
    have hi : inner ℂ x (E t x) = inner ℂ (E (t/2) x) (E (t/2) x) := by
      rw [he, ContinuousLinearMap.comp_apply]
      simpa only [esa] using ContinuousLinearMap.adjoint_inner_right (E (t/2)) x (E (t/2) x)
    rw [hi]
    exact inner_self_nonneg (𝕜 := ℂ)
  have u0 : U 0 = ContinuousLinearMap.id ℂ S.H := by
    apply S.by_bud
    intro w
    simp only [hU, P.space_zero, ContinuousLinearMap.id_apply]
  have uadd (u v) : U (u+v) = (U u).comp (U v) := by
    apply S.by_bud
    intro w
    simp only [hU, ContinuousLinearMap.comp_apply, P.space_add]
  have uinv (v) : (U (-v)).comp (U v) = ContinuousLinearMap.id ℂ S.H := by
    rw [← uadd, neg_add_cancel, u0]
  have unorm (v) (x : S.H) : ‖U v x‖ = ‖x‖ := by
    have hb (v) (x : S.H) : ‖U v x‖ ≤ ‖x‖ :=
      ((U v).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hUn v))
    apply le_antisymm (hb v x)
    have h := hb (-v) (U v x)
    simpa only [← ContinuousLinearMap.comp_apply, uinv, ContinuousLinearMap.id_apply] using h
  refine ⟨{
    E := E
    U := U
    time_on_word := hE
    space_on_word := hU
    time_zero := e0
    time_add := eadd
    time_norm := hEn
    time_adjoint := esa
    time_positive := epos
    space_zero := u0
    space_add := uadd
    space_inverse := uinv
    space_norm_preserving := unorm
    commute := ?_
    time_strong := ?_
    space_strong := ?_ }⟩
  · intro t v
    apply S.by_bud
    intro w
    simp only [ContinuousLinearMap.comp_apply, hE, hU, P.commute]
  · apply strong_from_plants S E hEn
    intro w
    simp only [hE]
    exact time_plants_continuous S P w
  · apply strong_from_plants S U hUn
    intro w
    simp only [hU]
    exact space_plants_continuous S P w

/-- Fixing the empty word fixes the vacuum; normalization comes from the
same kernel, and is not redefined by the flow construction. -/
theorem vacuum_time_fixed (F : TranslationFlow S P) (empty : W)
    (h : ∀ t, P.timeShift t empty = empty) (t : ℝ≥0) :
    F.E t (S.plant empty) = S.plant empty := by
  rw [F.time_on_word, h]

theorem vacuum_space_fixed (F : TranslationFlow S P) (empty : W)
    (h : ∀ v, P.spaceShift v empty = empty) (v : V) :
    F.U v (S.plant empty) = S.plant empty := by
  rw [F.space_on_word, h]

/-- No freedom to replace the reconstructed operators by an unrelated action. -/
theorem flow_unique (F G : TranslationFlow S P) : F.E = G.E ∧ F.U = G.U := by
  constructor
  · funext t
    exact S.by_bud (fun w => by rw [F.time_on_word, G.time_on_word])
  · funext v
    exact S.by_bud (fun w => by rw [F.space_on_word, G.space_on_word])

end Paper.CanonicalOS
