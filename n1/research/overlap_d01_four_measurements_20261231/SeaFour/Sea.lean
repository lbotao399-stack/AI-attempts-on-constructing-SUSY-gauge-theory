import SeaFour.Variation

/-! Both normalizations share one vacuum and one budget. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable (r : FixedRegulator) (U : r.gaugeConfig) {c d t : ℝ}
variable (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U) (ht : 0 < t) (hu : t ≤ 1)
variable (f k h l : Row r.geometry.n) (b e : Mark)
def dressed (c d : ℝ) (m : ℝ) : ℂ :=
  (gaugeDensity r.beta U:ℂ) * atom U f k h l c d b e m

include hc hd ht hu in
theorem dressed_path :
    PathBound t (density r t U * (bill U f k c t * bill U h l d t)) 7
      (dressed r U f k h l b e c d) := by
  by_cases a : gaugeDensity r.beta U = 0
  · simp only [density,dressed,a,Complex.ofReal_zero,zero_mul]
    exact ⟨le_rfl,by norm_num,fun _ _ => by simp [dressed,a],fun _ _ _ _ _ => by simp [SeaChiral.length,dressed,a]⟩
  have z := atom_path hc hd f k h l b e (show Active r.beta U t from ⟨a,ht,hu⟩)
    (ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U a t ht hu).le
  have p : ‖(gaugeDensity r.beta U:ℂ)‖ ≤ gaugeDensity r.beta U := by
    rw [Complex.norm_real,Real.norm_of_nonneg (gauge_density_nonnegative _ _)]
  simpa only [dressed,density,mul_assoc,zero_add] using prod_path (multiplier _ p t) z

include ht hu in
theorem tune_path : PathBound t 1 1 (fun m => (factorAt r m:ℂ)) := by
  apply negative_path (v:=factorAt r) ht.le
  · exact fun _ h => (factors r h.1 le_rfl h.2 hu).1
  · exact fun _ h _ s i => (factors r h.1 i s.2 hu).2.1
  · exact (factors r le_rfl le_rfl ht.le hu).2.2.1

theorem both {A C : ℝ} {v : ℝ → ℂ} (bound : PathBound t A C v) (ht : 0 < t)
    (hu : t ≤ 1) (N : ℕ) (q : ℕ → ℝ) (s : Monotone q) (z : 0 ≤ q 0) (w : q N ≤ t) :
    bothLengths r v N q ≤ (1+C)*A := by
  apply max_le
  · exact (bound.walk N q s z w).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) bound.nn)
  simpa only [one_mul] using (prod_path (tune_path r ht hu) bound).walk N q s z w

#print axioms XuGap.SeaFour.dressed
#print axioms XuGap.SeaFour.dressed_path
#print axioms XuGap.SeaFour.tune_path
#print axioms XuGap.SeaFour.both

end XuGap.SeaFour
