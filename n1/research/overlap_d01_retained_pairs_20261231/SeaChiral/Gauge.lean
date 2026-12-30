import SeaChiral.Partition

/-! The joint path pays one copy of the original positive gauge weight, before integration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
variable (r : FixedRegulator) (f k : Row r.geometry.n) (U : r.gaugeConfig)
variable {t x y c : ℝ} (ht : 0 < t) (hu : t ≤ 1)

theorem gauge_length (c : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    length (fun m => value r f k U m c) N q =
    gaugeDensity r.beta U * length (fun m => sliced U m f (partnerRow k) c) N q := by
  unfold length
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [value_eq,value_eq,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (gauge_density_nonnegative _ _)]

include ht hu in
theorem active_path (hc : c ∈ spectrumRows U) (N : ℕ) (q : ℕ → ℝ)
    (ord : Monotone q) (a : 0 < q 0) (b : q N ≤ t) :
    length (fun m => value r f k U m c) N q ^ 2 ≤
    4 * (((density r t U - density r 0 U) * component U (dual k) c ^ 2) *
      (density r t U * speed U t (dual f) c ^ 2)) := by
  rw [gauge_length]
  by_cases e : gaugeDensity r.beta U = 0
  · simp [density,e]
  have z := (ord (Nat.zero_le N)).trans b
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U e
  have j := open_path (show Active r.beta U (q 0) from ⟨e,a,z.trans hu⟩)
    (show Active r.beta U t from ⟨e,ht,hu⟩) z (p _ a (z.trans hu)).le (p _ ht hu).le
    f k hc (fun m hm => (p m (a.trans_le hm.1) (hm.2.trans hu)).le) N q ord le_rfl b
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left j (sq_nonneg _)).trans
  have w := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (baseline r U a (z.trans hu)) (density r t U))
      (sq_nonneg (component U (dual k) c))) (mul_nonneg (density_nn r U ht hu)
        (sq_nonneg (speed U t (dual f) c)))) (by norm_num : (0:ℝ) ≤ 4)
  apply le_trans _ w
  unfold density
  exact le_of_eq (by ring)

#print axioms XuGap.SeaChiral.gauge_length
#print axioms XuGap.SeaChiral.active_path

end XuGap.SeaChiral
