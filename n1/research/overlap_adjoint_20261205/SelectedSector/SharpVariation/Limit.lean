import SharpVariation.Maximum

/-! Sharp variation on the gauge field is integrable under a common bound on the finite reference partitions. Its integral on every event is the exact supremum of the corresponding finite integrals. -/
namespace XuGap.SharpVariation
noncomputable section
open scoped BigOperators

section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n] (U : Config n)
local notation "d" => ModeProduct.spectrum (overlap U)
variable (β : ℝ) {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
variable {ι : Type} [DecidableEq ι] [Fintype ι] (κ : ℝ → ι)
local notation "V" => fun (m : ℕ) (A : Config n) => CellMeasure.variation β A (mesh m) F
local notation "law" => linkMeasure n
variable (G : Config n → ℝ) (iG : Integrable G (linkMeasure n))
    (p : ∀ m A, CellMeasure.variation β A (mesh m) F ≤ G A)
local notation "M" => fun A : Config n => sharp A β F

include p in
theorem upper : M U ≤ G U := ciSup_le (fun m => p m U)

include b iG p

theorem integrable : Integrable M law := by
  refine iG.mono' (borel β F b).aestronglyMeasurable (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (nonnegative A β F)]
  exact upper A β F G p

theorem convergence (E : Set (Config n)) :
    Tendsto (fun m => ∫ A in E, V m A ∂law) atTop (𝓝 (∫ A in E, M A ∂law)) := by
  refine tendsto_integral_of_dominated_convergence G
    (fun m => (CellMeasure.measurable β _ (measurable m) F b).aestronglyMeasurable)
    iG.integrableOn (fun m => Eventually.of_forall fun A => ?_)
    (Eventually.of_forall fun A => limit A β F)
  rw [Real.norm_of_nonneg (CellMeasure.nonnegative _ _ _ _)]
  exact p m A

theorem ceiling (E : Set (Config n)) :
    (∫ A in E, M A ∂law) ≤ ∫ A in E, G A ∂law :=
  integral_mono (integrable β F b G iG p).integrableOn iG.integrableOn
    (fun A => upper A β F G p)

theorem test (hκ : ∀ c, MeasurableSet {x | κ x = c}) (E : Set (Config n)) :
    (∫ A in E, CellMeasure.variation β A κ F ∂law) ≤ ∫ A in E, M A ∂law :=
  CellMeasure.restricted β κ hκ F b _ (integrable β F b G iG p)
    (fun A => universal A β F κ) E

theorem least (E : Set (Config n)) :
    (∫ A in E, M A ∂law) = ⨆ m, ∫ A in E, V m A ∂law := by
  have u (m : ℕ) : (∫ A in E, V m A ∂law) ≤ ∫ A in E, M A ∂law :=
    test β F b _ G iG p (measurable m) E
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt u (fun w h => ?_)).symm
  exact ((convergence β F b G iG p E).eventually (lt_mem_nhds h)).exists

end

/-! Integrate after the fieldwise maximum over all cells. The full massless density suffices whenever the transformed rows are bounded at every scale. -/
section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ)
    (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ z : ℝ, 0 < z → ∀ i,
      length (F A i ᵥ* ModeProduct.changeBasis (overlap A) z) ≤ B i)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "R" => ∏ i, B i
local notation "G" => fun A : Config n => ModeProduct.density β A 0
local notation "W" => fun A : Config n => (gaugeDensity β A : ℂ) * fieldWord A masslessTuning k (F A)
local notation "V" => fun A : Config n => sharp A β F
local notation "K" => PairedCells.count k * ∏ i, B i
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include even p in
theorem point : V U ≤ G U * K :=
  upper U β F _ (fun m A => SpectralWindows.point β A even F B p (mesh m))

include even p b in
theorem controlled : Integrable V law :=
  integrable β F b _ ((ModeProduct.integrable β 0).mul_const _)
    (fun m A => SpectralWindows.point β A even F B p (mesh m))

include lo even b p

theorem total : (∫ A, V A ∂law) / base ≤ K := by
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_comm,← ModeProduct.partition β lo even,
    ← integral_mul_const]
  exact integral_mono (controlled β even F b B p)
    ((ModeProduct.integrable β 0).mul_const _) (fun A => point β A even F B p)

include L hE forced in
theorem crossing : (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) / base ≤ Real.exp (-t) * K := by
  haveI := BlockNoise.finite n
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_assoc,mul_comm _ base]
  refine (PathMaximum.weighted L E hE forced (controlled β even F b B p)
    (fun A => nonnegative A β F)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact (div_le_iff₀ (BareBound.zero_mass β lo even)).mp
    (total β lo even F b B p) |>.trans_eq (mul_comm _ _)

end

/-! Vanishing of the full variation along actual stages, including the supremum inside the gauge integral. Only one low equation window has to shrink. -/
section
open SpectralWindows (price rows)
open Filter Topology MeasureTheory ActualFiniteSU2OverlapU01
open OrderedBound (length)
variable {k : ℕ} (s : Finset (Fin k)) (t : ℕ → Fin k → ℝ)
    (ht : ∀ l i, 0 < t l i)
    (B : Fin k → ℝ) (hB : ∀ i, 0 ≤ B i)
    (j : Fin k) (hj : j ∉ s)
    (u : Fin k → ℝ) (hu : ∀ i, 0 < u i)
    (above : ∀ l i, i ∈ s → u i ≤ t l i)
    (below : ∀ l i, i ∉ s → t l i ≤ u i)
    (low : Tendsto (fun l => t l j) atTop (𝓝 0))
local notation "C" => ∏ i ∈ Finset.univ.erase j, price s u B i
variable (q : ActualU1FiniteStages)
    (F : ∀ l, (q l).gaugeConfig → Fin k → (q l).slots → ℂ)
    (b : ∀ l i z, Measurable (fun A => F l A i z))
    (p : ∀ l A, gaugeDensity (q l).beta A ≠ 0 → ∀ i,
      (q l).spacing^2 * length (F l A i) ≤ B i)
local notation "W" => fun l => rows (FixedRegulator.spacing (q l)) s (t l) (F l)

local notation "V" => fun (l : ℕ) (A : FixedRegulator.gaugeConfig (q l)) =>
  sharp A (FixedRegulator.beta (q l)) (W l)
local notation "law" => fun l => linkMeasure (Geometry.n (FixedRegulator.geometry (q l)))

include ht hB hj hu above below low b p

theorem cells : Tendsto (fun l => (∫ A, V l A ∂(law l)) / (actualU1VacuumDenominator (q l)).re)
    atTop (𝓝 0) := by
  have h := (SpectralWindows.shrink s t B hB j hj u hu above below low).const_mul
    (PairedCells.count k)
  rw [mul_zero] at h
  refine squeeze_zero (fun l => ?_) (fun l => ?_) h
  · exact div_nonneg (integral_nonneg (fun A => nonnegative A _ _))
      (BareBound.zero_mass (q l).beta (q l).geometry.lower (q l).geometry.even).le
  exact total (q l).beta (q l).geometry.lower (q l).geometry.even (W l)
    (SpectralWindows.measurable _ _ _ _ (b l)) (price s (t l) B)
    (fun A => SpectralWindows.bound (q l).beta A _ (q l).spacing_pos s _ (ht l) _ B (p l))

end

end
end XuGap.SharpVariation
#print axioms XuGap.SharpVariation.upper
#print axioms XuGap.SharpVariation.integrable
#print axioms XuGap.SharpVariation.convergence
#print axioms XuGap.SharpVariation.ceiling
#print axioms XuGap.SharpVariation.test
#print axioms XuGap.SharpVariation.least
#print axioms XuGap.SharpVariation.point
#print axioms XuGap.SharpVariation.controlled
#print axioms XuGap.SharpVariation.total
#print axioms XuGap.SharpVariation.crossing
#print axioms XuGap.SharpVariation.cells
