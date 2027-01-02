import Su2Mass.Scale

/-! Same-cutoff comparison at every source degree. No limit between different cutoffs occurs in the premise or the conclusion. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

open ActualD01SpectralProjection

structure MassEndpoint : Prop where
  squared {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    vacuum U m ^ 2 = (massive U m).det
  product {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    (vacuum U m).re^4 = ∏ i, (energyEigen U i + m^2 * (1-energyEigen U i))
  spectrum {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (ha : gaugeDensity β U ≠ 0) (i : Slot n) :
    energyEigen U i ∈ Set.Icc (0:ℝ) 1
  monotone {m t : ℝ} (r : FixedRegulator) (hm : 0 ≤ m) (hmt : m ≤ t) :
    massZ r m ≤ massZ r t
  partition {m t : ℝ} (r : FixedRegulator) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |massZ r m - massZ r t| ≤ massZ r 1 *
      (((slotCount r.geometry.n).factorial:ℝ) * ((slotCount r.geometry.n:ℝ) * |m-t|))
  localBound {r : FixedRegulator} {m t : ℝ} {P : SourcePolynomial r} (hm : m ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (U : r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testDensity r m P U‖ ≤ massWeight r 1 U * ((slotCount r.geometry.n).factorial : ℝ) * testNorm r 1 P ∧
    ‖testDensity r m P U - testDensity r t P U‖ ≤
      massWeight r 1 U * ((slotCount r.geometry.n).factorial : ℝ) *
        ((slotCount r.geometry.n:ℝ) * |m-t|) * testNorm r 1 P
  normalized {r : FixedRegulator} {m t : ℝ} {P : SourcePolynomial r} (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m -
      testDensity r t P U / denominator (n := r.geometry.n) r.beta t‖ ≤
    massWeight r 1 U / massZ r 1 * (massPrice r * |m-t| * testNorm r 1 P)
  variationBound {r : FixedRegulator} {m t : ℝ} {P : SourcePolynomial r} (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Set r.gaugeConfig) (h : finiteTest r 1 P) :
    (∫ U in S, ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m -
      testDensity r t P U / denominator (n := r.geometry.n) r.beta t‖
      ∂linkMeasure r.geometry.n) ≤ massPrice r * |m-t| * testNorm r 1 P
  comparison {r : FixedRegulator} {P : SourcePolynomial r} (S : Set r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testIntegral r (temporaryMass r) P S - testIntegral r 0 P S‖ ≤ massVariation r P S ∧
    massVariation r P S ≤ massPrice r * |temporaryMass r - 0| * testNorm r 1 P
  trajectory (r : FixedRegulator) :
    0 < temporaryMass r ∧
    temporaryMass r ≤ 1 / (r.geometry.n:ℝ)^r.geometry.n ∧
    temporaryMass r / r.spacing ≤ 1 / (r.geometry.n:ℝ)^r.geometry.n ∧
    2^slotCount r.geometry.n * massPrice r * temporaryMass r ≤
      1 / (r.geometry.n:ℝ)^r.geometry.n
  stage (r : FixedRegulator) :
    (temporaryStage r).reference = r ∧ (temporaryStage r).mass = temporaryMass r ∧
    (temporaryStage r).rho = temporaryMass r / r.spacing ∧ 0 < (temporaryStage r).rho
  massLimit (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop) :
    Tendsto (fun j => temporaryMass (R j)) atTop (𝓝[>] 0) ∧
    Tendsto (fun j => temporaryMass (R j) / (R j).spacing) atTop (𝓝[>] 0)
  array (r : FixedRegulator)
    (S : Finset (Fin (slotCount r.geometry.n)) → Set r.gaugeConfig) :
    (∑ I, massVariation r (coordinateWord r I) (S I)) ≤
      1 / (r.geometry.n:ℝ)^r.geometry.n
  arrayLimit (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (S : ∀ j, Finset (Fin (slotCount (R j).geometry.n)) → Set (R j).gaugeConfig) :
    Tendsto (fun j => ∑ I, massVariation (R j) (coordinateWord (R j) I) (S j I)) atTop (𝓝 0)
  event (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (P : ∀ j, SourcePolynomial (R j)) (S : ∀ j, Set (R j).gaugeConfig)
    {K : ℝ} {q : ℕ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in atTop, finiteTest (R j) 1 (P j) ∧
      testNorm (R j) 1 (P j) ≤ K * ((R j).geometry.n:ℝ)^q) :
    (∀ᶠ j in atTop, massVariation (R j) (P j) (S j) ≤ K / ((R j).geometry.n:ℝ)) ∧
    Tendsto (fun j => massVariation (R j) (P j) (S j)) atTop (𝓝 0) ∧
    Tendsto (fun j => testIntegral (R j) (temporaryMass (R j)) (P j) (S j) -
      testIntegral (R j) 0 (P j) (S j)) atTop (𝓝 0)
  rate (r : FixedRegulator) {K : ℝ} {q : ℕ}
    (hK : 0 ≤ K) (hq : q+1 ≤ r.geometry.n) {x : ℝ}
    (hx : x ≤ K * (r.geometry.n:ℝ)^q) :
    massPrice r * |temporaryMass r - 0| * x ≤ K / (r.geometry.n:ℝ)
  rows {r : FixedRegulator} {J : Type} (I : Finset J) (Q : J → ActualU1FiniteSourceRequest r)
    (c : J → r.gaugeConfig → ℂ) {K : ℝ} {q L : ℕ} (hK : 1 ≤ K)
    (hi : (I.card:ℝ) ≤ K * (r.geometry.n:ℝ)^q)
    (h : ∀ i ∈ I, (Q i).degree ≤ L ∧ Measurable (c i) ∧ Measurable (Q i).rows ∧
      ∀ U, gaugeDensity r.beta U ≠ 0 →
        ‖c i U‖ ≤ K * (r.geometry.n:ℝ)^q ∧
        ∀ j, len ((Q i).rows U j) ≤ K * (r.geometry.n:ℝ)^q) :
    finiteTest r 1 (∑ i ∈ I, insertion r (c i) (Q i).rows) ∧
    testNorm r 1 (∑ i ∈ I, insertion r (c i) (Q i).rows) ≤
      K^(L+2) * (r.geometry.n:ℝ)^(q*(L+2))
  polynomial (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (S : ∀ j, Set (R j).gaugeConfig) {J : ℕ → Type} (I : ∀ j, Finset (J j))
    (Q : ∀ j, J j → ActualU1FiniteSourceRequest (R j))
    (c : ∀ j, J j → (R j).gaugeConfig → ℂ) {K : ℝ} {q L : ℕ} (hK : 1 ≤ K)
    (h : ∀ᶠ j in atTop, ((I j).card:ℝ) ≤ K * ((R j).geometry.n:ℝ)^q ∧
      ∀ i ∈ I j, (Q j i).degree ≤ L ∧ Measurable (c j i) ∧ Measurable (Q j i).rows ∧
        ∀ U, gaugeDensity (R j).beta U ≠ 0 →
          ‖c j i U‖ ≤ K * ((R j).geometry.n:ℝ)^q ∧
          ∀ l, len ((Q j i).rows U l) ≤ K * ((R j).geometry.n:ℝ)^q) :
    let P := fun j => ∑ i ∈ I j, insertion (R j) (c j i) (Q j i).rows
    Tendsto (fun j => massVariation (R j) (P j) (S j)) atTop (𝓝 0) ∧
    Tendsto (fun j => testIntegral (R j) (temporaryMass (R j)) (P j) (S j) -
      testIntegral (R j) 0 (P j) (S j)) atTop (𝓝 0)
  spectator (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (Q : ∀ j, ActualU1FiniteSourceRequest (R j))
    (c : ∀ j, (R j).gaugeConfig → ℂ) (S : ∀ j, Set (R j).gaugeConfig)
    {K : ℝ} {q : ℕ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in atTop, finiteTest (R j) 1 (insertion (R j) (c j) (Q j).rows) ∧
      testNorm (R j) 1 (insertion (R j) (c j) (Q j).rows) ≤ K * ((R j).geometry.n:ℝ)^q) :
    Tendsto (fun j => measured (R j) (temporaryMass (R j)) (Q j) (c j) (S j) -
      measured (R j) masslessTuning (Q j) (c j) (S j)) atTop (𝓝 0)
  residual (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (Q : ∀ j, ActualU1FiniteSourceRequest (R j))
    {K : ℝ} {q : ℕ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in atTop, finiteTest (R j) 1 (insertion (R j) (fun _ => 1) (Q j).rows) ∧
      testNorm (R j) 1 (insertion (R j) (fun _ => 1) (Q j).rows) ≤ K * ((R j).geometry.n:ℝ)^q) :
    Tendsto (fun j => (temporaryStage (R j)).read (Q j).degree (Q j).rows -
      (R j).originalExpectation (Q j).degree (Q j).rows) atTop (𝓝 0)
  singular (r : FixedRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ,
      seesModes r U f ∧
      coefficient r masslessTuning ⟨modeCount r U,fun _ => f⟩ U ≠ 0 ∧
      ∃ c : r.gaugeConfig → ℂ, Continuous c ∧
        0 < (measured r masslessTuning ⟨modeCount r U,fun _ => f⟩ c Set.univ).re ∧
        Tendsto (fun m => measured r m ⟨modeCount r U,fun _ => f⟩ c Set.univ)
          (𝓝[>] 0) (𝓝 (measured r masslessTuning ⟨modeCount r U,fun _ => f⟩ c Set.univ)) ∧
        ∀ᶠ m in 𝓝[>] (0:ℝ), 0 < (measured r m ⟨modeCount r U,fun _ => f⟩ c Set.univ).re

end XuGap.Su2Construction
end
