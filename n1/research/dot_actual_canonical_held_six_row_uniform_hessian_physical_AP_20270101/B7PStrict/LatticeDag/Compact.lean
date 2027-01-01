import LatticeDag.CompactDefs
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import LatticeGap.Checks.Dim
import XuGap.ActualU1AdmittedPolarityU01
import XuGap.ActualU1SourceWellDefinedU01

/-!
# Tools: linearity, integrability, countable dense sets

The step from the bounds to a limit is upstream's (`Selection.lean`). The tools here are used by other files.
* Test functions with support in one ball are separable (`separable`).
* Correlation functions are linear in each label (`corr_add_left`, `corr_smul_left`). This needs that the integrals over the
  gauge field exist (`good_integrable`), from upstream's U01.
-/

noncomputable section
namespace LatticeDag
namespace Compact

/-! ## Sequences -/
section
open Filter Topology Function

/-- A property of tuples that is linear in each entry holds if it holds on a spanning set. -/
theorem multi_ind {L : Type*} [AddCommGroup L] [Module ℂ L] {k : ℕ} (P : (Fin k → L) → Prop) (B : Set L)
    (hB : Submodule.span ℂ B = ⊤) (h0 : ∀ v, (∀ j, v j ∈ B) → P v)
    (hz : ∀ v a, P (update v a 0))
    (hadd : ∀ v a x y, P (update v a x) → P (update v a y) → P (update v a (x + y)))
    (hsmul : ∀ v a (c : ℂ) x, P (update v a x) → P (update v a (c • x))) : ∀ v, P v := by
  classical
  have key : ∀ S : Finset (Fin k), ∀ v : Fin k → L, (∀ j, j ∉ S → v j ∈ B) → P v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun v h => h0 v fun j => h j (by simp)
    | insert a S ha ih =>
      intro v h
      have : ∀ x ∈ Submodule.span ℂ B, P (update v a x) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ih _ fun j hj => ?_
          by_cases e : j = a
          · subst e; simpa using hx
          · rw [update_of_ne e]; exact h j (by simp [e, hj])
        | zero => exact hz v a
        | add x y _ _ hx hy => exact hadd v a x y hx hy
        | smul c x _ hx => exact hsmul v a c x hx
      simpa using this (v a) (hB ▸ Submodule.mem_top)
  exact fun v => key Finset.univ v fun j hj => (hj (Finset.mem_univ j)).elim

/-- Bounded functionals, additive in each entry, that converge on dense sets converge everywhere. -/
theorem extend {E : Type*} [AddCommGroup E] [Module ℂ E] {k : ℕ} (p : Seminorm ℂ E)
    (D : Fin k → Submodule ℂ E) (T : Fin k → Set E) (hTD : ∀ j, T j ⊆ D j)
    (hT : ∀ j, ∀ f ∈ D j, ∀ δ > 0, ∃ t ∈ T j, p (f - t) < δ) (Λ : ℕ → (Fin k → E) → ℂ) (C : ℝ)
    (hadd : ∀ᶠ N in atTop, ∀ f, (∀ j, f j ∈ D j) → ∀ a, ∀ t ∈ D a,
      Λ N f - Λ N (update f a t) = Λ N (update f a (f a - t)))
    (hb : ∀ᶠ N in atTop, ∀ f, (∀ j, f j ∈ D j) → ‖Λ N f‖ ≤ C * ∏ j, p (f j))
    (hc : ∀ f, (∀ j, f j ∈ T j) → ∃ l, Tendsto (fun N => Λ N f) atTop (𝓝 l)) :
    ∀ f, (∀ j, f j ∈ D j) → ∃ l, Tendsto (fun N => Λ N f) atTop (𝓝 l) := by
  classical
  have key : ∀ S : Finset (Fin k), ∀ f : Fin k → E, (∀ j, f j ∈ D j) → (∀ j, j ∉ S → f j ∈ T j) →
      ∃ l, Tendsto (fun N => Λ N f) atTop (𝓝 l) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun f _ h => hc f fun j => h j (by simp)
    | insert a S ha ih =>
      intro f hf h
      apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff']
      intro δ hδ
      set M : ℝ := |C| * ∏ j ∈ Finset.univ.erase a, p (f j)
      have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ => apply_nonneg p _)
      obtain ⟨t, ht, hpt⟩ := hT a (f a) (hf a) (δ / 4 / (M + 1)) (by positivity)
      have htD := hTD a ht
      have hu : ∀ x ∈ D a, ∀ j, update f a x j ∈ D j := by
        intro x hx j
        by_cases e : j = a
        · subst e; simpa using hx
        · rw [update_of_ne e]; exact hf j
      obtain ⟨l, hl⟩ := ih (update f a t) (hu t htD) fun j hj => by
        by_cases e : j = a
        · subst e; simpa using ht
        · rw [update_of_ne e]; exact h j (by simp [e, hj])
      have hsmall : ∀ᶠ N in atTop, ‖Λ N f - Λ N (update f a t)‖ < δ / 4 := by
        filter_upwards [hadd, hb] with N h1 h2
        rw [h1 f hf a t htD]
        have h3 := h2 _ (hu (f a - t) (sub_mem (hf a) htD))
        have h4 : ∏ j, p (update f a (f a - t) j) = p (f a - t) * ∏ j ∈ Finset.univ.erase a, p (f j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), update_self]
          congr 1
          exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [h4] at h3
        calc _ ≤ _ := h3
          _ ≤ |C| * (p (f a - t) * ∏ j ∈ Finset.univ.erase a, p (f j)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (apply_nonneg p _)
              (Finset.prod_nonneg fun j _ => apply_nonneg p _))
          _ = p (f a - t) * M := by simp only [M]; ring
          _ ≤ δ / 4 / (M + 1) * M := mul_le_mul_of_nonneg_right hpt.le hM
          _ < δ / 4 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
      have hlim : ∀ᶠ N in atTop, ‖Λ N (update f a t) - l‖ < δ / 4 := by
        have := (Metric.tendsto_nhds.1 hl) (δ / 4) (by positivity)
        simpa only [dist_eq_norm] using this
      obtain ⟨N0, h0⟩ := eventually_atTop.1 (hsmall.and hlim)
      have near : ∀ N ≥ N0, ‖Λ N f - l‖ < δ / 2 := fun N hN => by
        have := norm_add_le (Λ N f - Λ N (update f a t)) (Λ N (update f a t) - l)
        rw [sub_add_sub_cancel] at this
        linarith [(h0 N hN).1, (h0 N hN).2]
      refine ⟨N0, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have := norm_sub_le (Λ N f - l) (Λ N0 f - l)
      rw [sub_sub_sub_cancel_right] at this
      linarith [near N hN, near N0 le_rfl]
  exact fun f hf => key Finset.univ f hf fun j hj => (hj (Finset.mem_univ j)).elim

/-- One subsequence for countably many sequences, of which only the bounded ones matter. -/
theorem diag {J : Type*} [Countable J] (X : ℕ → J → ℂ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ j, (∃ C : ℝ, ∀ᶠ N in atTop, ‖X N j‖ ≤ C) →
      ∃ l, Tendsto (fun N => X (c N) j) atTop (𝓝 l) := by
  classical
  have hC : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ((∃ C : ℝ, ∀ᶠ N in atTop, ‖X N j‖ ≤ C) → ∀ᶠ N in atTop, ‖X N j‖ ≤ C) := by
    intro j
    by_cases h : ∃ C : ℝ, ∀ᶠ N in atTop, ‖X N j‖ ≤ C
    · obtain ⟨C, h⟩ := h
      exact ⟨max C 0, le_max_right _ _, fun _ => h.mono fun N hN => hN.trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h' => (h h').elim⟩
  choose C hC0 hC using hC
  let Y : ℕ → J → ℂ := fun N j => if ‖X N j‖ ≤ C j then X N j else 0
  have hK : IsCompact (Set.pi Set.univ fun j => Metric.closedBall (0 : ℂ) (C j)) :=
    isCompact_univ_pi fun j => isCompact_closedBall _ _
  have hY : ∀ N, Y N ∈ Set.pi Set.univ fun j => Metric.closedBall (0 : ℂ) (C j) := by
    intro N j _
    simp only [Y, mem_closedBall_zero_iff]
    split
    · assumption
    · simpa using hC0 j
  obtain ⟨l, -, c, hc, h⟩ := hK.isSeqCompact hY
  refine ⟨c, hc, fun j hj => ⟨l j, ?_⟩⟩
  refine ((tendsto_pi_nhds.1 h) j).congr' ?_
  filter_upwards [hc.tendsto_atTop.eventually (hC j hj)] with N hN
  simp [Y, hN]

end

/-! ## Test functions -/
section
open Filter Topology Function SchwartzMap

/-- Schwartz functions with support in one ball are separable in all seminorms: finitely many
derivatives are continuous functions on the ball. -/
theorem separable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : ℝ) (D : Set 𝓢(E, ℂ)) (hD : ∀ f ∈ D, tsupport f ⊆ Metric.closedBall 0 ρ) :
    ∃ T ⊆ D, T.Countable ∧ ∀ s : Finset (ℕ × ℕ), ∀ f ∈ D, ∀ δ > 0, ∃ t ∈ T,
      s.sup (schwartzSeminormFamily ℂ E ℂ) (f - t) < δ := by
  classical
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set E := Metric.closedBall 0 ρ
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  haveI hfin : ∀ n : ℕ, FiniteDimensional ℝ (E [×n]→L[ℝ] ℂ) := fun n =>
    Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      (E [×n]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => E) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  haveI : ∀ n : ℕ, ProperSpace (E [×n]→L[ℝ] ℂ) := fun n => FiniteDimensional.proper ℝ _
  haveI : ∀ n : ℕ, SecondCountableTopology (E [×n]→L[ℝ] ℂ) := fun n => inferInstance
  let Φ : D → ∀ n : ℕ, C(K, E [×n]→L[ℝ] ℂ) := fun f n =>
    ⟨fun x => iteratedFDeriv ℝ n f.1 x,
      ((f.1.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val⟩
  letI : TopologicalSpace D := TopologicalSpace.induced Φ inferInstance
  haveI : SecondCountableTopology D := TopologicalSpace.secondCountableTopology_induced _ _ Φ
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense D
  refine ⟨Subtype.val '' T, fun _ ⟨t, _, h⟩ => h ▸ t.2, hTc.image _, fun s f hf δ hδ => ?_⟩
  have hΦ : Continuous Φ := continuous_induced_dom
  -- a common size
  obtain ⟨R, hR, hRb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ q ∈ s, (max ρ 0) ^ q.1 ≤ R := by
    refine ⟨1 + ∑ q ∈ s, (max ρ 0) ^ q.1, by positivity, fun q hq => ?_⟩
    have := Finset.single_le_sum (f := fun q : ℕ × ℕ => (max ρ 0) ^ q.1) (fun q _ => by positivity) hq
    linarith
  have ho : ∀ q ∈ s, {t : D | dist (Φ t q.2) (Φ ⟨f, hf⟩ q.2) < δ / 2 / R} ∈ 𝓝 (⟨f, hf⟩ : D) := by
    intro q _
    have h1 : Continuous fun t : D => Φ t q.2 := (continuous_apply q.2).comp hΦ
    exact (h1.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; positivity)
  have hn := (Finset.iInter_mem_sets s).2 ho
  obtain ⟨t, ht, htT⟩ := mem_closure_iff_nhds.1 (hTd ⟨f, hf⟩) _ hn
  refine ⟨t.1, ⟨t, htT, rfl⟩, ?_⟩
  refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (a := δ / 2) (by positivity) fun q hq => ?_) (half_lt_self hδ)
  have hq' : dist (Φ t q.2) (Φ ⟨f, hf⟩ q.2) < δ / 2 / R := by
    have := Set.mem_iInter₂.1 ht q hq
    exact this
  refine SchwartzMap.seminorm_le_bound ℂ q.1 q.2 (f - t.1) (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ q.2 (f - t.1) x = iteratedFDeriv ℝ q.2 f x - iteratedFDeriv ℝ q.2 t.1 x := by
    have h1 : ((f - t.1 : 𝓢(E, ℂ)) : E → ℂ) = (f : E → ℂ) + (-(t.1 : E → ℂ)) := by
      funext y; exact sub_eq_add_neg _ _
    have h2 : iteratedFDeriv ℝ q.2 (-(t.1 : E → ℂ)) x = - iteratedFDeriv ℝ q.2 t.1 x := iteratedFDeriv_neg_apply
    have h3 : ContDiff ℝ q.2 (-(t.1 : E → ℂ)) := (t.1.smooth _).neg
    rw [h1, iteratedFDeriv_add_apply ((f.smooth _).contDiffAt) h3.contDiffAt, h2, sub_eq_add_neg]
  by_cases hx : x ∈ K
  · have h3 : ‖iteratedFDeriv ℝ q.2 (f - t.1) x‖ ≤ δ / 2 / R := by
      rw [hsub, ← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist (f := Φ t q.2) (g := Φ ⟨f, hf⟩ q.2) ⟨x, hx⟩).trans hq'.le
    have h4 : ‖x‖ ^ q.1 ≤ R := (pow_le_pow_left₀ (norm_nonneg _)
      ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _)) _).trans (hRb q hq)
    calc _ ≤ R * (δ / 2 / R) := mul_le_mul h4 h3 (norm_nonneg _) hR.le
      _ = δ / 2 := by field_simp
  · have z : ∀ g ∈ D, iteratedFDeriv ℝ q.2 g x = 0 := fun g hg => by
      by_contra h0
      exact hx (hD g hg (support_iteratedFDeriv_subset (𝕜 := ℝ) q.2 (mem_support.2 h0)))
    rw [hsub, z f hf, z t.1 t.2]
    simp; positivity

end

/-! ## Correlation functions are linear in each entry -/
section
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1GaugeContinuityU01

variable {n : ℕ} [NeZero n]

/-- Finite sums `Σ c(U) w` with continuous coefficients. -/
def Good (n : ℕ) [NeZero n] : Submodule ℂ (Config n → Obs n) :=
  Submodule.span ℂ {O | ∃ c : Config n → ℂ, Continuous c ∧ ∃ w : Obs n, O = fun U => c U • w}

theorem good_smul {c : Config n → ℂ} (hc : Continuous c) (w : Obs n) : (fun U => c U • w) ∈ Good n :=
  Submodule.subset_span ⟨c, hc, w, rfl⟩

theorem good_mul {A B : Config n → Obs n} (hA : A ∈ Good n) (hB : B ∈ Good n) : A * B ∈ Good n := by
  have h := Submodule.mul_mem_mul hA hB
  unfold Good at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨c, hc, w, rfl⟩, _, ⟨d, hd, v, rfl⟩, rfl⟩
  refine ⟨fun U => c U * d U, hc.mul hd, w * v, ?_⟩
  funext U
  exact smul_mul_smul_comm _ _ _ _

theorem good_const (w : Obs n) : (fun _ => w) ∈ Good n := by
  simpa using good_smul (n := n) (c := fun _ => 1) continuous_const w

theorem good_row {f : Config n → Slot n → ℂ} (hf : ∀ i, Continuous fun U => f U i) :
    (fun U => row (f U)) ∈ Good n := by
  have : (fun U => row (f U)) = ∑ i, fun U => f U i • FreeAlgebra.ι ℂ i := by
    funext U; simp [row]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => good_smul (hf i) _

omit [NeZero n] in
theorem fund (l : Link n) : Continuous fun U : Config n => fundamental (U l) :=
  fundamental_continuous.comp (continuous_apply l)

theorem holonomy_continuous (ss : List Step) : ∀ x : Site n, Continuous fun U : Config n => holonomy U x ss := by
  induction ss with
  | nil => exact fun x => continuous_const
  | cons s ss ih =>
    intro x
    refine Continuous.mul ?_ (ih _)
    unfold edge
    split
    · exact fund _
    · exact (fund _).matrix_conjTranspose

theorem curvatureCoord_continuous (x : Site n) (ρ σ : Fin 4) (a : Fin 3) :
    Continuous fun U : Config n => curvatureCoord U x ρ σ a := by
  unfold curvatureCoord clover
  refine continuous_const.mul (traceReal_continuous.comp (continuous_const.mul
    (Continuous.const_smul ?_ (1/8 : ℂ))))
  exact continuous_finsetSum _ fun p _ =>
    (holonomy_continuous _ x).sub (holonomy_continuous _ x).matrix_conjTranspose

theorem wilsonDiff_continuous (μ : Fin 4) : Continuous fun U : Config n => wilsonDiff U μ :=
  ((shift_continuous (n := n) μ).sub (shift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)

theorem spinDiffs_continuous (ds : List (Fin 4)) : Continuous fun U : Config n => spinDiffs U ds := by
  induction ds with
  | nil => exact continuous_const
  | cons μ ds ih => exact (wilsonDiff_continuous μ).mul ih

theorem colorDiffs_continuous (ds : List (Fin 4)) (v : Config n → Site n → Fin 3 → ℂ)
    (hv : ∀ x a, Continuous fun U => v U x a) :
    ∀ x a, Continuous fun U : Config n => ds.foldr (colorDiff U) (v U) x a := by
  induction ds with
  | nil => exact hv
  | cons μ ds ih =>
    intro x a
    refine continuous_const.mul (Continuous.sub ?_ ?_) <;> refine continuous_finsetSum _ fun b _ => ?_
    · exact (Complex.continuous_ofReal.comp ((adjColor_continuous a b).comp
        (continuous_apply (x, μ)))).mul (ih (advance x μ) b)
    · exact (Complex.continuous_ofReal.comp ((adjColor_continuous b a).comp
        (continuous_apply (retreat x μ, μ)))).mul (ih (retreat x μ) b)

theorem good_factor (x : Site n) (p : Factor) : (fun U => factorAt U x p) ∈ Good n := by
  obtain ⟨l | l, a⟩ := p
  · rename_i ρ σ
    simp only [factorAt, Algebra.algebraMap_eq_smul_one]
    exact good_smul (colorDiffs_continuous l (fun U y b => (curvatureCoord U y ρ σ b : ℂ))
      (fun y b => Complex.continuous_ofReal.comp (curvatureCoord_continuous y ρ σ b)) x a) _
  · simp only [factorAt]
    exact good_row fun i => (continuous_apply i).comp ((continuous_apply _).comp (spinDiffs_continuous l))

theorem good_poly (a : ℝ) (x : Site n) (P : Raw) : (fun U => polyAt a U x P) ∈ Good n := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using good_const _
  | grade1 p =>
    simp only [polyAt, FreeAlgebra.lift_ι_apply]
    exact (Good n).smul_mem _ (good_factor x p)
  | mul P Q hP hQ => simp only [map_mul]; exact good_mul hP hQ
  | add P Q hP hQ => simp only [map_add]; exact (Good n).add_mem hP hQ

theorem berezin_continuous (β m : ℝ) (w : Obs n) :
    Continuous fun U : Config n => (gaugeDensity β U : ℂ) * berezin U m w := by
  simp only [berezin, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  refine continuous_finsetSum _ fun l _ => ?_
  have h := actual_weighted_word_continuous (n := n) β m l.toList.length
    (fun _ j i => if i = l.toList.get j then 1 else 0) continuous_const
    fun U h => XuGap.ActualU1AdmittedPolarityU01.actual_slack_admitted β U h
  refine (h.const_smul ((FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap w).coeff l)).congr fun U => ?_
  simp only [smul_eq_mul]
  exact mul_left_comm _ _ _

/-- The integrals in `expect` exist. Without this `expect` would not be additive. Upstream's bound on
the support of the gauge weight is used. -/
theorem good_integrable (β m : ℝ) {O : Config n → Obs n} (hO : O ∈ Good n) :
    Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (O U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  induction hO using Submodule.span_induction with
  | mem O h =>
    obtain ⟨c, hc, w, rfl⟩ := h
    simp only [map_smul, smul_eq_mul, mul_left_comm]
    exact (hc.mul (berezin_continuous β m w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | zero => simp
  | add A B _ _ hA hB =>
    have := hA.add hB
    exact this.congr (Filter.Eventually.of_forall fun U => by simp only [Pi.add_apply, map_add, mul_add])
  | smul c A _ hA =>
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
    exact hA.const_mul c

theorem expect_add (β m : ℝ) {A B : Config n → Obs n} (hA : A ∈ Good n) (hB : B ∈ Good n) :
    expect β m (A + B) = expect β m A + expect β m B := by
  simp only [expect, Pi.add_apply, map_add, mul_add]
  rw [integral_add (good_integrable β m hA) (good_integrable β m hB), add_div]

theorem expect_smul (β m : ℝ) (c : ℂ) (A : Config n → Obs n) :
    expect β m (c • A) = c * expect β m A := by
  simp only [expect, Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
  rw [integral_const_mul, mul_div_assoc]

variable {tr : Trajectory} (R : Renormalization tr)

theorem good_smear (i N : ℕ) (V : Label) (f : Test) : R.smear i N V f ∈ Good (tr.size i N) := by
  have : R.smear i N V f = ∑ x, (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (R.ren i N V).support,
      profile γ f (tr.pos i N x) • fun U => polyAt (tr.a N) U x (R.ren i N V γ) := by
    funext U; simp [Renormalization.smear, Finsupp.sum, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ =>
    Submodule.smul_mem _ _ (good_poly _ x _))

theorem good_field (i N : ℕ) (V : Label) (f : Test) : R.field i N V f ∈ Good (tr.size i N) :=
  (Good _).sub_mem (good_smear R i N V f) (good_const _)

theorem profile_add (γ : List (Fin 4)) (f g : Test) : profile γ (f + g) = profile γ f + profile γ g := by
  induction γ with
  | nil => rfl
  | cons μ γ ih => simp only [profile, List.foldr_cons] at ih ⊢; rw [ih, map_add]

theorem profile_smul (γ : List (Fin 4)) (c : ℂ) (f : Test) : profile γ (c • f) = c • profile γ f := by
  induction γ with
  | nil => rfl
  | cons μ γ ih => simp only [profile, List.foldr_cons] at ih ⊢; rw [ih, map_smul]

theorem smear_add_left (i N : ℕ) (V W : Label) (f : Test) :
    R.smear i N (V + W) f = R.smear i N V f + R.smear i N W f := by
  funext U
  simp only [Renormalization.smear, Pi.add_apply, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_add, Finsupp.sum_add_index' (by simp) (by simp)]

theorem smear_smul_left (i N : ℕ) (c : ℂ) (V : Label) (f : Test) :
    R.smear i N (c • V) f = c • R.smear i N V f := by
  funext U
  simp only [Renormalization.smear, Pi.smul_apply, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (c • R.ren i N V).sum (fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P) =
      c • (R.ren i N V).sum fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P := by
    rw [Finsupp.sum_smul_index' fun γ => by simp, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun γ _ => by rw [map_smul, smul_comm]
  rw [h, smul_comm c]

theorem smear_add_right (i N : ℕ) (V : Label) (f g : Test) :
    R.smear i N V (f + g) = R.smear i N V f + R.smear i N V g := by
  funext U
  simp only [Renormalization.smear, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_add]
  simp only [Finsupp.sum, profile_add, add_apply, add_smul, Finset.sum_add_distrib]

theorem smear_smul_right (i N : ℕ) (c : ℂ) (V : Label) (f : Test) :
    R.smear i N V (c • f) = c • R.smear i N V f := by
  funext U
  simp only [Renormalization.smear, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_comm c]
  simp only [Finsupp.sum, profile_smul, smul_apply, smul_assoc, Finset.smul_sum]

theorem field_eq (i N : ℕ) (V : Label) (f : Test) : R.field i N V f =
    R.smear i N V f - fun _ => algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) (R.smear i N V f)) := rfl

theorem field_add_left (i N : ℕ) (V W : Label) (f : Test) :
    R.field i N (V + W) f = R.field i N V f + R.field i N W f := by
  simp only [field_eq, smear_add_left, expect_add _ _ (good_smear R i N V f) (good_smear R i N W f), map_add]
  funext U; simp only [Pi.add_apply, Pi.sub_apply]; abel

theorem field_smul_left (i N : ℕ) (c : ℂ) (V : Label) (f : Test) :
    R.field i N (c • V) f = c • R.field i N V f := by
  simp only [field_eq, smear_smul_left, expect_smul]
  funext U; simp only [Pi.smul_apply, Pi.sub_apply, smul_sub, map_mul]; rw [← Algebra.smul_def]

theorem field_smul_right (i N : ℕ) (c : ℂ) (V : Label) (f : Test) :
    R.field i N V (c • f) = c • R.field i N V f := by
  simp only [field_eq, smear_smul_right, expect_smul]
  funext U; simp only [Pi.smul_apply, Pi.sub_apply, smul_sub, map_mul]; rw [← Algebra.smul_def]

/-- The expectation of an ordered product. -/
def ev (i N : ℕ) {k : ℕ} (g : Fin k → Config (tr.size i N) → Obs (tr.size i N)) : ℂ :=
  expect (tr.β i N) (tr.m i N) (MultilinearMap.mkPiAlgebraFin ℂ k _ g)

theorem corr_eq (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) :
    R.corr i N V f = ev i N fun j => R.field i N (V j) (f j) := by
  unfold Renormalization.corr ev
  congr 1
  funext U
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  refine Eq.trans ?_ (map_list_prod (Pi.evalRingHom (fun _ : Config (tr.size i N) => Obs (tr.size i N)) U) _).symm
  rw [List.map_ofFn]
  rfl

theorem good_prod {k : ℕ} (g : Fin k → Config n → Obs n) (hg : ∀ j, g j ∈ Good n) :
    MultilinearMap.mkPiAlgebraFin ℂ k _ g ∈ Good n := by
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  have : ∀ l : List (Config n → Obs n), (∀ x ∈ l, x ∈ Good n) → l.prod ∈ Good n := by
    intro l
    induction l with
    | nil => exact fun _ => good_const 1
    | cons a l ih =>
      intro h
      rw [List.prod_cons]
      exact good_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  exact this _ (by simpa [List.forall_mem_ofFn_iff] using hg)

theorem ev_add (i N : ℕ) {k : ℕ} (g : Fin k → Config (tr.size i N) → Obs (tr.size i N))
    (hg : ∀ j, g j ∈ Good _) (a : Fin k) {x y} (hx : x ∈ Good _) (hy : y ∈ Good _) :
    ev i N (update g a (x + y)) = ev i N (update g a x) + ev i N (update g a y) := by
  have hu : ∀ z ∈ Good (tr.size i N), ∀ j, update g a z j ∈ Good _ := by
    intro z hz j
    by_cases e : j = a
    · subst e; simpa using hz
    · rw [update_of_ne e]; exact hg j
  unfold ev
  rw [MultilinearMap.map_update_add, expect_add _ _ (good_prod _ (hu x hx)) (good_prod _ (hu y hy))]

theorem ev_smul (i N : ℕ) {k : ℕ} (g : Fin k → Config (tr.size i N) → Obs (tr.size i N))
    (a : Fin k) (c : ℂ) (x) : ev i N (update g a (c • x)) = c * ev i N (update g a x) := by
  unfold ev
  rw [MultilinearMap.map_update_smul, expect_smul]

theorem upd_left (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (x : Label) :
    (fun j => R.field i N (update V a x j) (f j)) = update (fun j => R.field i N (V j) (f j)) a (R.field i N x (f a)) := by
  funext j
  by_cases e : j = a
  · subst e; simp
  · simp [update_of_ne e]

/-- Correlation functions are additive in each label. -/
theorem corr_add_left (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (x y : Label) :
    R.corr i N (update V a (x + y)) f = R.corr i N (update V a x) f + R.corr i N (update V a y) f := by
  simp only [corr_eq, upd_left, field_add_left]
  exact ev_add i N _ (fun j => good_field R i N _ _) a (good_field R i N _ _) (good_field R i N _ _)

theorem corr_smul_left (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (c : ℂ) (x : Label) :
    R.corr i N (update V a (c • x)) f = c * R.corr i N (update V a x) f := by
  simp only [corr_eq, upd_left, field_smul_left, ev_smul]

end

/-! ## Supports in time order -/
section
open Filter Topology Function Set GoT LatticeGap

/-- Supports one after the other in time have a positive distance in time and lie in one ball.
(The proof in `Map/CompactnessPart.lean`, which imports more.) -/
theorem margin {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) :
    ∃ ρ ε : ℝ, 0 < ε ∧ (∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ) ∧
      ∀ j j', j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), x 0 + ε ≤ y 0 := by
  classical
  have hb : ∀ j, ∃ ρ : ℝ, tsupport (f j) ⊆ Metric.closedBall 0 ρ := fun j =>
    (h.1 j).isCompact.isBounded.subset_closedBall 0
  choose ρ hρ using hb
  have he : ∀ q : Fin k × Fin k, ∃ ε : ℝ, 0 < ε ∧ (q.1 < q.2 →
      ∀ x ∈ tsupport (f q.1), ∀ y ∈ tsupport (f q.2), x 0 + ε ≤ y 0) := by
    intro q
    by_cases hq : q.1 < q.2
    · have hc : IsCompact (tsupport (f q.1) ×ˢ tsupport (f q.2)) :=
        (h.1 q.1).isCompact.prod (h.1 q.2).isCompact
      rcases (tsupport (f q.1) ×ˢ tsupport (f q.2)).eq_empty_or_nonempty with h0 | h0
      · refine ⟨1, one_pos, fun _ x hx y hy => ?_⟩
        have : (x, y) ∈ tsupport (f q.1) ×ˢ tsupport (f q.2) := ⟨hx, hy⟩
        rw [h0] at this
        exact this.elim
      · have hf : Continuous fun z : E4 × E4 => z.2 0 - z.1 0 := by fun_prop
        obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn h0 hf.continuousOn
        refine ⟨z.2 0 - z.1 0, sub_pos.2 (h.2 _ _ hq _ hz.1 _ hz.2), fun _ x hx y hy => ?_⟩
        have := hm (show (x, y) ∈ _ from ⟨hx, hy⟩)
        simp only [mem_setOf_eq] at this
        linarith
    · exact ⟨1, one_pos, fun h => (hq h).elim⟩
  choose ε hε hs using he
  obtain ⟨r, hr⟩ := (Set.finite_range ρ).bddAbove
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, δ ≤ ε q := by
    rcases isEmpty_or_nonempty (Fin k × Fin k) with h0 | h0
    · exact ⟨1, one_pos, fun q => (h0.false q).elim⟩
    · obtain ⟨q, hq⟩ := Finite.exists_min ε
      exact ⟨ε q, hε q, hq⟩
  refine ⟨r, δ, hδ, fun j => (hρ j).trans (Metric.closedBall_subset_closedBall (hr ⟨j, rfl⟩)), ?_⟩
  intro j j' hj x hx y hy
  have := hs (j, j') hj x hx y hy
  linarith [hd (j, j')]

end
end Compact

end LatticeDag
