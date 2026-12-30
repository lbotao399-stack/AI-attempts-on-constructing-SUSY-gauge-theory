import OriginalGroupedPhysicalBinding851
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The literal original index has a finite roster. Sum every sector
exactly, including zero, and retain the same original vacuum on a
normalized conditional auxiliary history with the actual bare Haar
marginal. The physical complete probe and grouped minor bound remain
the explicit original source hypotheses. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace Overlap.SeaMass.GroupedCharge

variable {n : ℕ} [NeZero n]

def originalSectorRoster (n : ℕ) : Finset ℤ :=
  Finset.Icc (- (Fintype.card (Slot n):ℤ)) (Fintype.card (Slot n):ℤ)

theorem half_index_in_roster (U : Config n) :
    originalHalfIndex U ∈ originalSectorRoster n := by
  have hp := Submodule.finrank_le (plusZeroModes U)
  have hm := Submodule.finrank_le (minusZeroModes U)
  rw [Module.finrank_fintype_fun_eq_card] at hp hm
  unfold originalSectorRoster originalHalfIndex originalIndex
  rw [Finset.mem_Icc]
  omega

section FiniteSector
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (Q : Ω → ℤ) (G : Ω → ℝ) (Z : ℝ)

theorem sum_all_sectorSource (S : Finset ℤ)
    (hQ : ∀ U, Q U ∈ S)
    (hG : ∀ q ∈ S, Integrable (fun U => if Q U=q then G U else 0) μ) :
    (∑ q ∈ S, sectorSource μ Q G Z q) = (∫ U, G U ∂μ)/Z := by
  unfold sectorSource
  rw [← Finset.sum_div, ← integral_finsetSum S hG]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [Finset.sum_eq_single (Q U)]
  · simp
  · intro q _ hn
    simp [Ne.symm hn]
  · exact fun hn => False.elim (hn (hQ U))

end FiniteSector

/-- One actual same-history roster. Conditional auxiliary sampling is
normalized on the literal original bare Haar marginal. Rows can use
all held actual choices, not just the gauge marginal. -/
structure OriginalHistoryRoster (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  drawMeasure : Measure Ω
  gauge : Ω → Config n
  gauge_measurable : Measurable gauge
  originalMarginal : Measure.map gauge drawMeasure = linkMeasure n
  count : Fin 4 → ℕ
  rows : (j : Fin 4) → Ω → Fin (count j) → Slot n → ℂ

section History
variable {Ω : Type*} [MeasurableSpace Ω]

def historyPairedDensity (R : OriginalHistoryRoster Ω n) (β m : ℝ)
    (j : Fin 4) (ω : Ω) : ℝ :=
  originalPairedDensity β m (pairedWeylSign j) (fun _ => R.rows j ω) (R.gauge ω)

def historyCharge (R : OriginalHistoryRoster Ω n) : Fin 4 → ℝ :=
  pairedCharge (R.count 0:ℝ) (R.count 1:ℝ) (R.count 2:ℝ) (R.count 3:ℝ)

def historyIndex (R : OriginalHistoryRoster Ω n) (ω : Ω) : ℤ :=
  originalHalfIndex (R.gauge ω)

omit [NeZero n] in
/-- Actual gauge-only integrals (including the original vacuum) do
not change under the normalized auxiliary conditional sampling. -/
theorem history_gauge_integral (R : OriginalHistoryRoster Ω n) (F : Config n → ℝ)
    (hF : AEStronglyMeasurable F (linkMeasure n)) :
    (∫ ω, F (R.gauge ω) ∂R.drawMeasure) = ∫ U, F U ∂linkMeasure n := by
  rw [← R.originalMarginal] at hF ⊢
  exact (integral_map R.gauge_measurable.aemeasurable hF).symm

/-- Full integrated literal grouped physical density. No selection
of favorable index sectors and no auxiliary scalar normalizer. -/
theorem original_history_grouped_bound
    (R : OriginalHistoryRoster Ω n) (β m r t K : ℝ)
    (G : Ω → ℝ) (C : Fin 4 → ℝ)
    (hr : (R.count 0:ℝ)+(R.count 1:ℝ)+(R.count 2:ℝ)+(R.count 3:ℝ)=2*r)
    (ht : 1 ≤ t) (hK : 0 ≤ K) (hZ : 0 < (denominator (n:=n) β m).re)
    (hC : ∀ j, 0 ≤ C j)
    (hP : ∀ j ω, 0 ≤ historyPairedDensity R β m j ω)
    (hI : ∀ j q, Integrable (fun ω => if historyIndex R ω=q
      then historyPairedDensity R β m j ω else 0) R.drawMeasure)
    (hGI : ∀ q, Integrable (fun ω => if historyIndex R ω=q then G ω else 0) R.drawMeasure)
    (hpI : ∀ j, Integrable (fun ω => historyPairedDensity R β m j ω *
      Real.exp (t*((historyIndex R ω:ℝ)-historyCharge R j))) R.drawMeasure)
    (hnI : ∀ j, Integrable (fun ω => historyPairedDensity R β m j ω *
      Real.exp ((-t)*((historyIndex R ω:ℝ)-historyCharge R j))) R.drawMeasure)
    (hp : ∀ j, signedSource R.drawMeasure (historyIndex R)
      (historyPairedDensity R β m j) (denominator (n:=n) β m).re (historyCharge R j) t ≤ C j)
    (hn : ∀ j, signedSource R.drawMeasure (historyIndex R)
      (historyPairedDensity R β m j) (denominator (n:=n) β m).re (historyCharge R j) (-t) ≤ C j)
    (hHolder : ∀ q, sectorSource R.drawMeasure (historyIndex R) G
      (denominator (n:=n) β m).re q ≤ K*Real.exp (t*r/2) *
      root4 (sectorSource R.drawMeasure (historyIndex R) (historyPairedDensity R β m 0)
          (denominator (n:=n) β m).re q *
        sectorSource R.drawMeasure (historyIndex R) (historyPairedDensity R β m 1)
          (denominator (n:=n) β m).re q *
        sectorSource R.drawMeasure (historyIndex R) (historyPairedDensity R β m 2)
          (denominator (n:=n) β m).re q *
        sectorSource R.drawMeasure (historyIndex R) (historyPairedDensity R β m 3)
          (denominator (n:=n) β m).re q)) :
    (∫ ω, G ω ∂R.drawMeasure) / (denominator (n:=n) β m).re ≤
      K * root4 (C 0*C 1*C 2*C 3) *
        (Real.exp r * ∑' q : ℤ, Real.exp (-|(q:ℝ)|)) := by
  have hsum := sum_all_sectorSource R.drawMeasure (historyIndex R) G
    (denominator (n:=n) β m).re (originalSectorRoster n)
    (fun ω => half_index_in_roster (R.gauge ω)) (fun q _ => hGI q)
  rw [← hsum]
  exact grouped_actual_four_sector_sources R.drawMeasure (historyIndex R)
    (historyPairedDensity R β m) (denominator (n:=n) β m).re (originalSectorRoster n)
    (sectorSource R.drawMeasure (historyIndex R) G (denominator (n:=n) β m).re)
    C (R.count 0:ℝ) (R.count 1:ℝ) (R.count 2:ℝ) (R.count 3:ℝ)
    r t K (by positivity) (by positivity) (by positivity) (by positivity)
    hr ht hK hZ hC hP hI hpI hnI hp hn (fun q _ => hHolder q)

end History
#print axioms Overlap.SeaMass.GroupedCharge.half_index_in_roster
#print axioms Overlap.SeaMass.GroupedCharge.sum_all_sectorSource
#print axioms Overlap.SeaMass.GroupedCharge.history_gauge_integral
#print axioms Overlap.SeaMass.GroupedCharge.historyPairedDensity
#print axioms Overlap.SeaMass.GroupedCharge.original_history_grouped_bound
end Overlap.SeaMass.GroupedCharge
