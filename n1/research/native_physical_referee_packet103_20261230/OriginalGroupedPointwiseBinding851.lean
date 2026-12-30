import OriginalGroupedHolder851

/-! Final original-history receiver with literal pointwise grouped
paired-source bound; the sector Hölder integral is now proved, not
assumed. The actual physical marked signed probe and pointwise
quaternionic minor bound are named inputs. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace Overlap.SeaMass.GroupedCharge

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]

theorem original_history_grouped_from_pointwise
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
    (hPoint : ∀ ω, G ω ≤ K*Real.exp (t*r/2) *
      root4 (historyPairedDensity R β m 0 ω * historyPairedDensity R β m 1 ω *
        historyPairedDensity R β m 2 ω * historyPairedDensity R β m 3 ω)) :
    (∫ ω, G ω ∂R.drawMeasure) / (denominator (n:=n) β m).re ≤
      K * root4 (C 0*C 1*C 2*C 3) *
        (Real.exp r * ∑' q : ℤ, Real.exp (-|(q:ℝ)|)) := by
  apply original_history_grouped_bound R β m r t K G C hr ht hK hZ hC hP hI hGI hpI hnI hp hn
  intro q
  exact sector_holder_of_pointwise (μ:=R.drawMeasure) (historyIndex R)
    (historyPairedDensity R β m) G q (denominator (n:=n) β m).re
    (K*Real.exp (t*r/2)) hZ (by positivity) hP (fun j => hI j q) (hGI q)
    (fun ω _ => hPoint ω)

#print axioms Overlap.SeaMass.GroupedCharge.original_history_grouped_from_pointwise
end Overlap.SeaMass.GroupedCharge
