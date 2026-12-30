import TargetSchwingerAux

namespace Paper.TargetSourceQuantifiers
open MeasureTheory Filter Matrix
open scoped Topology SchwartzMap
noncomputable section

/-- Equality of the actual time-factor-weighted Euclidean source on the test support is
    enough for exact literal Schwinger equality. No outside-tube value is needed. -/
theorem schwinger_eq_of_eqOn_support (T : QuantumTheory) {k : ℕ}
    (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)) (K : (Fin k → Space) → ℂ)
    (heq : ∀ y ∈ tsupport f, (∏ j, timeFactor (l j)) * T.continued l (euclidean y) = K y) :
    T.schwinger l f = ∫ y : Fin k → Space, f y * K y := by
  unfold QuantumTheory.schwinger
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport f
  · rw [mul_assoc, heq y hy]
  · have hz : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [hz]

/-- Once the actual finite/cutoff comparison converges to the measurable Euclidean coordinate,
    its a.e. exact Schwinger identification gives the literal sector integral and the same limit. -/
theorem sector_limit_of_coordinate {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsFiniteMeasure P] (T : S → QuantumTheory) {k : ℕ}
    (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)) (w : S → ℂ) (M : ℝ)
    (hw : AEStronglyMeasurable w P) (hb : ∀ᵐ s ∂P, ‖w s‖ ≤ M)
    (he : (fun s => (T s).schwinger l f) =ᵐ[P] w) (u : ℕ → ℂ)
    (hu : Tendsto u atTop (𝓝 (∫ s, w s ∂P))) :
    Integrable (fun s => (T s).schwinger l f) P ∧
      Tendsto u atTop (𝓝 (∫ s, (T s).schwinger l f ∂P)) := by
  refine ⟨TargetSchwingerAux.sector_integrable_of_bounded_coordinate P T l f w M hw hb he, ?_⟩
  rw [integral_congr_ae he]
  exact hu

/-- Canonical positive-scale Schwartz pullback, with an irrelevant value at scale zero. -/
def scaledTest (f : 𝓢(Space,ℂ)) (s : ℝ) : 𝓢(Space,ℂ) :=
  if hs : s = 0 then f else
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=Space) (Units.mk0 s⁻¹ (inv_ne_zero hs))) f

/-- The actual rescaled test specified in `Interacting` exists at every positive scale. -/
theorem scaledTest_eval (f : 𝓢(Space,ℂ)) {s : ℝ} (hs : 0 < s) (x : Space) :
    scaledTest f s (s • x) = f x := by
  simp [scaledTest, ne_of_gt hs, Units.smul_def, smul_smul]

/-- Every test family satisfying the target's exact scaling clause agrees at positive scales
    with the canonical pullback. Values at nonpositive scales are irrelevant. -/
theorem scaledTest_unique (f : 𝓢(Space,ℂ)) (f' : ℝ → 𝓢(Space,ℂ))
    (hf : ∀ s > 0, ∀ x, f' s (s • x) = f x) {s : ℝ} (hs : 0 < s) :
    f' s = scaledTest f s := by
  ext y
  have h1 := hf s hs (s⁻¹ • y)
  have h2 := scaledTest_eval f hs (s⁻¹ • y)
  simpa [smul_smul, ne_of_gt hs] using h1.trans h2.symm

/-- Exact all-rescaling target quantifier is equivalent to its canonical Schwartz family.
    This does not prove absence of a power limit; that is the physical spectral input. -/
theorem allRescalings_iff_canonical (T : QuantumTheory) (Ω : T.domain)
    (d : ℝ) (L : 𝓢(Space,ℂ) → 𝓢(Space,ℂ) → ℂ) :
    (∀ (f g : 𝓢(Space,ℂ)) (f' g' : ℝ → 𝓢(Space,ℂ)),
      (∀ s > 0, ∀ x, f' s (s • x) = f x) →
      (∀ s > 0, ∀ x, g' s (s • x) = g x) →
      Tendsto (fun s => (s ^ (-d) : ℝ) * T.twoPoint Ω (f' s) (g' s)) (𝓝[>] 0) (𝓝 (L f g))) ↔
    (∀ f g : 𝓢(Space,ℂ),
      Tendsto (fun s => (s ^ (-d) : ℝ) * T.twoPoint Ω (scaledTest f s) (scaledTest g s)) (𝓝[>] 0) (𝓝 (L f g))) := by
  constructor
  · intro h f g
    exact h f g (scaledTest f) (scaledTest g) (fun s hs x => scaledTest_eval f hs x)
      (fun s hs x => scaledTest_eval g hs x)
  · intro h f g f' g' hf hg
    refine (h f g).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hp : 0 < s := hs
    rw [scaledTest_unique f f' hf hp, scaledTest_unique g g' hg hp]

#print axioms schwinger_eq_of_eqOn_support
#print axioms sector_limit_of_coordinate
#print axioms scaledTest_eval
#print axioms allRescalings_iff_canonical
end
end Paper.TargetSourceQuantifiers
