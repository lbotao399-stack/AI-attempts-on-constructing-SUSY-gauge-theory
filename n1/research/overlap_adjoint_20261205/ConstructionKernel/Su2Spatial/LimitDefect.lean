import Su2Spatial.ZeroReading

/-! The same two limits pass the negative part exactly. The transfer applies also to any eventual sharper finite lower bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem nested_nontrivial : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
  refine ⟨fun he => ?_⟩
  have h : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by
    rw [he]
    exact eventually_bot
  obtain ⟨_,h'⟩ := (eventually_curry_iff.mp h).exists
  exact h'.exists.choose_spec

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem commonThermal.jointPair (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) (g : cellTest d Q) :
    Tendsto (fun p : ℕ × ℕ => timePair (R p.1 p.2) m (P (R p.1 p.2)) (Q (R p.1 p.2)))
      (atTop.curry atTop) (𝓝 (zeroPair R m P Q)) :=
  (nested_limit (X:=fun t j => timePair (R t j) m (P (R t j)) (Q (R t j)))
    (fun t => (hs.words t).pair h.spatial g.spatial)).mp (hc.pair hs h g)

theorem commonThermal.defect (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) :
    Tendsto (fun t => max 0 (-(spatialPair (R t) m P P).re))
      atTop (𝓝 (max 0 (-(zeroPair R m P P).re))) :=
  tendsto_const_nhds.max (Complex.continuous_re.continuousAt.tendsto.comp (hc.pair hs h h)).neg

theorem commonThermal.lower (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) {e : ℝ}
    (he : ∀ᶠ t in atTop, ∀ᶠ j in atTop, -e ≤ (timePair (R t j) m (P (R t j)) (P (R t j))).re) :
    -e ≤ (zeroPair R m P P).re := by
  letI := nested_nontrivial
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (hc.jointPair hs h h)) (eventually_curry_iff.mpr he)

theorem commonThermal.bounds (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : cellTest b P) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ s : FixedRegulator, surrounds b s.geometry.n →
        testNorm s m (P s) ≤ M ∧ ‖testIntegral s m (P s) Set.univ‖ ≤ M ∧
        ‖timePair s m (P s) (P s)‖ ≤ M^2 ∧ max 0 (-(timePair s m (P s) (P s)).re) ≤ M^2) ∧
      (∀ᶠ t in atTop, ‖spatialRead (R t) m P‖ ≤ M ∧
        ‖spatialPair (R t) m P P‖ ≤ M^2 ∧ max 0 (-(spatialPair (R t) m P P).re) ≤ M^2) ∧
      ‖zeroTemperature R m P‖ ≤ M ∧ ‖zeroPair R m P P‖ ≤ M^2 ∧
        max 0 (-(zeroPair R m P P).re) ≤ M^2 := by
  obtain ⟨M,hM,hb⟩ := h.bound hm hu
  have h1 : ∀ᶠ t in atTop, ‖spatialRead (R t) m P‖ ≤ M ∧
      ‖spatialPair (R t) m P P‖ ≤ M^2 ∧ max 0 (-(spatialPair (R t) m P P).re) ≤ M^2 := by
    filter_upwards [hs.large b] with t ht
    exact ⟨le_of_tendsto ((hs.words t).converges h.spatial).norm
        (ht.mono fun _ hj => (hb _ hj).2.1),
      le_of_tendsto ((hs.words t).pair h.spatial h.spatial).norm
        (ht.mono fun _ hj => (hb _ hj).2.2.1),
      le_of_tendsto ((hs.words t).defect h.spatial) (ht.mono fun _ hj => (hb _ hj).2.2.2)⟩
  exact ⟨M,hM,hb,h1,le_of_tendsto (hc.converges hs h).norm (h1.mono fun _ ht => ht.1),
    le_of_tendsto (hc.pair hs h h).norm (h1.mono fun _ ht => ht.2.1),
    le_of_tendsto (hc.defect hs h) (h1.mono fun _ ht => ht.2.2)⟩

end Thermal.Su2Construction
end
