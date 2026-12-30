import SupportedCore
import LocalAverage
import LusinCore
import BorelSelection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory Measure Filter
open scoped Topology ENNReal
namespace DotD12Assembly

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]

noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

structure Selected (μ : Measure X) (F : X → Y) (G : Set X)
    (words : ℕ → Y → ℂ) (coords : ℕ → Y → ℝ) where
  K : Set Y
  K1 : Set Y
  Kcore : Set Y
  point : Y
  sector : X
  initial_compact : IsCompact K
  initial_good : K ⊆ F '' G
  initial_mass : (1/2 : ℝ≥0∞) < μ.map F K
  continuity_compact : IsCompact K1
  continuity_subset : K1 ⊆ K
  continuity_mass : (1/2 : ℝ≥0∞) < μ.map F K1
  word_continuity : ∀ j, ContinuousOn (words j) K1
  core_is_support : Kcore = ((μ.map F).restrict K1).support
  core_compact : IsCompact Kcore
  core_subset : Kcore ⊆ K1
  core_mass : μ.map F Kcore = μ.map F K1
  point_stages : ∀ n, point ∈ DotD12Selection.stages Kcore coords n
  point_unique : ∀ z, (∀ n, z ∈ DotD12Selection.stages Kcore coords n) → z = point
  sector_good : sector ∈ G
  sector_point : F sector = point
  sector_unique : ∀ z ∈ G, F z = point → z = sector
  neighborhood_pos : ∀ n, 0 < μ.map F (Metric.ball point (radius n) ∩ Kcore)
  word_limit : ∀ j, Tendsto
    (fun n ↦ ∫ y, words j y ∂DotD12Average.localLaw (μ.map F)
      (Metric.ball point (radius n) ∩ Kcore)) atTop (𝓝 (words j point))

/-- Assemble precisely the selected-sector measure and word-expectation
step of D12 from one probability, one coordinate map, and one conull
good set. Physical input is explicit, not constructed by this theorem. -/
theorem selected_sector (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → Y) (G : Set X) (words : ℕ → Y → ℂ) (coords : ℕ → Y → ℝ)
    [InnerRegularCompactLTTop (μ.map F)]
    (hG : MeasurableSet G) (hF : Measurable F) (hinj : InjOn F G)
    (hfull : μ G = 1) (hwords : ∀ j, Measurable (words j))
    (hcoords : ∀ n, Continuous (coords n))
    (hsep : ∀ x y, (∀ n, coords n x = coords n y) → x = y) :
    Nonempty (Selected μ F G words coords) := by
  let ν := μ.map F
  letI : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hF.aemeasurable
  obtain ⟨K, hKG, hK, hKm⟩ :=
    DotD12Borel.good_image_compact μ hG hF hinj hfull
      (a := (1/2 : ℝ≥0∞)) (by norm_num)
  obtain ⟨K1, hK1, hK1K, hK1m, hcont⟩ :=
    DotD12Lusin.simultaneous_lusin ν K words (1/2) hK hwords hKm
  have hp : 0 < ν K1 := (by norm_num : (0 : ℝ≥0∞) < 1/2).trans hK1m
  let C := (ν.restrict K1).support
  obtain ⟨hC, hCK, hCm, hCn, _⟩ := DotD12.supported_core ν hK1 hp
  obtain ⟨y, hy, hyuniq⟩ := DotD12Selection.lex_unique C coords hC hCn hcoords hsep
  have hyC : y ∈ C := hy 0
  obtain ⟨ell, hell, hyell⟩ := hKG (hK1K (hCK hyC))
  let s : ℕ → Set Y := fun n => Metric.ball y (radius n) ∩ C
  have hs_pos : ∀ n, 0 < ν (s n) := by
    intro n
    apply DotD12.core_local_mass ν hK1 hp hyC Metric.isOpen_ball
    exact Metric.mem_ball_self (by unfold radius; positivity)
  have hmeas : ∀ n, MeasurableSet (s n) :=
    fun _ => Metric.isOpen_ball.measurableSet.inter hC.isClosed.measurableSet
  have hshrinking : ∀ δ > 0, ∀ᶠ n in atTop, s n ⊆ C ∩ Metric.ball y δ := by
    intro δ hδ
    have hrad : Tendsto radius atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.1 hrad).2 δ hδ] with n hn
    intro z hz
    exact ⟨hz.2, lt_trans hz.1 hn⟩
  have havg : ∀ j, Tendsto
      (fun n ↦ ∫ z, words j z ∂DotD12Average.localLaw ν (s n)) atTop
        (𝓝 (words j y)) := by
    intro j
    have hWC : ContinuousOn (words j) C := (hcont j).mono hCK
    have hintC : IntegrableOn (words j) C ν := ContinuousOn.integrableOn_compact hC hWC
    have hint : ∀ n, Integrable (words j) (DotD12Average.localLaw ν (s n)) := by
      intro n
      have hi : IntegrableOn (words j) (s n) ν := hintC.mono_set inter_subset_right
      apply hi.smul_measure
      exact ENNReal.inv_ne_top.mpr (ne_of_gt (hs_pos n))
    exact DotD12Average.local_average_tendsto ν C y (words j) s
      (hWC y hyC) hmeas hs_pos hint hshrinking
  exact ⟨{
    K := K, K1 := K1, Kcore := C, point := y, sector := ell
    initial_compact := hK, initial_good := hKG, initial_mass := hKm
    continuity_compact := hK1, continuity_subset := hK1K, continuity_mass := hK1m
    word_continuity := hcont, core_is_support := rfl, core_compact := hC
    core_subset := hCK, core_mass := hCm, point_stages := hy, point_unique := hyuniq
    sector_good := hell, sector_point := hyell
    sector_unique := fun z hz hzF => hinj hz hell (hzF.trans hyell.symm)
    neighborhood_pos := hs_pos, word_limit := havg }⟩

end DotD12Assembly
#print axioms DotD12Assembly.selected_sector
