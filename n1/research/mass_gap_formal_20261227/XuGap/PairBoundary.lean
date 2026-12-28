import XuGap.PairGaugeLaw

/-!
# Two explicitly enumerated lattice ensembles

Both vacuum and marked quantities below use the original link
integral. A coefficient supported on singular fields must never be
computed as a function under the normalized vacuum law alone.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap

inductive PairBoundary
  | ap
  | magnetic

variable {n : ℕ} [NeZero n]

def PairBoundary.faceProduct (b : PairBoundary) (β : ℝ) (U : BoxGauge n) : ℝ :=
  match b with
  | .ap => gaugeDensity β U
  | .magnetic => magneticDensity β U

def PairBoundary.dirac (b : PairBoundary) (U : BoxGauge n) : CBlock (FullSlot n) :=
  match b with
  | .ap => physicalOverlap U
  | .magnetic => magneticOverlap U

def PairBoundary.vac (b : PairBoundary) (β : ℝ) (U : BoxGauge n) : ℝ :=
  match b with
  | .ap => vacuumDensity β U
  | .magnetic => magneticVacuum β U

def PairBoundary.law (b : PairBoundary) (n : ℕ) [NeZero n] (β : ℝ) : Measure (BoxGauge n) :=
  match b with
  | .ap => vacuumLaw n β
  | .magnetic => magneticLaw n β

def PairBoundary.partition (b : PairBoundary) (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  match b with
  | .ap => majoranaPartition n β
  | .magnetic => magneticPartition n β

def PairBoundary.mark (b : PairBoundary) (β : ℝ) (f g : BoxSite n → ℝ)
    (U : BoxGauge n) : ℝ :=
  b.faceProduct β U * plusPairValue (b.dirac U) f g

def PairBoundary.numerator (b : PairBoundary) (β : ℝ) (f g : BoxSite n → ℝ) : ℝ :=
  ∫ U, b.mark β f g U ∂boxHaar n

def PairBoundary.pairMean (b : PairBoundary) (β : ℝ) (f g : BoxSite n → ℝ) : ℝ :=
  b.numerator β f g / b.partition n β

variable (b : PairBoundary) {U : BoxGauge n} {β : ℝ} {f g : BoxSite n → ℝ}

theorem PairBoundary.charged (hu : b.faceProduct β U ≠ 0) :
    chargedOverlap (b.dirac U) := by
  cases b with
  | ap => exact physical_charged (gaugeRegion_mem (β := β) hu)
  | magnetic => exact magnetic_charged (magneticRegion_mem (β := β) hu)

theorem PairBoundary.gauge_nonneg (β : ℝ) (U : BoxGauge n) : 0 ≤ b.faceProduct β U := by
  cases b
  · exact gaugeDensity_nonneg β U
  · exact magneticDensity_nonneg β U

theorem PairBoundary.vac_formula (β : ℝ) (U : BoxGauge n) :
    b.vac β U = b.faceProduct β U * (chargePf (b.dirac U)).re := by
  cases b
  · simp only [vac, vacuumDensity, majoranaPf, majoranaMatrix, massiveOverlap_zero,
      faceProduct, chargePf, dirac]
  · rfl

theorem PairBoundary.vac_continuous (β : ℝ) : Continuous (b.vac (n := n) β) := by
  cases b
  · exact vacuumDensity_continuous β
  · exact magneticVacuum_continuous β

theorem PairBoundary.vac_nonneg (hn : Even n) (β : ℝ) (U : BoxGauge n) : 0 ≤ b.vac β U := by
  cases b
  · exact vacuumDensity_nonneg hn β U
  · exact magneticVacuum_nonneg hn β U

theorem PairBoundary.partition_eq (n : ℕ) [NeZero n] (β : ℝ) :
    b.partition n β = ∫ U, b.vac β U ∂boxHaar n := by cases b <;> rfl

theorem PairBoundary.partition_pos (hn : Even n) (β : ℝ) : 0 < b.partition n β := by
  cases b
  · exact majoranaPartition_pos hn β
  · exact magneticPartition_pos hn β

theorem PairBoundary.mark_gauge (β : ℝ) (hf : plusTests f g) (l : BoxSite n → GaugeSU)
    (U : BoxGauge n) : b.mark β f g (gaugeChange l U) = b.mark β f g U := by
  cases b
  · simp only [mark, faceProduct, dirac, gaugeDensity_gauge, physicalPair_gauge hf]
  · simp only [mark, faceProduct, dirac, magneticDensity_gauge, magneticPair_gauge hf]

theorem PairBoundary.mark_continuous (β : ℝ) (f g : BoxSite n → ℝ) :
    Continuous (b.mark β f g) := by
  cases b
  · exact (gaugeDensity_continuous β).mul ((plusPair_continuous f g).comp physicalOverlap_continuous)
  · exact (magneticDensity_continuous β).mul ((plusPair_continuous f g).comp magneticOverlap_continuous)

theorem PairBoundary.mark_integrable (β : ℝ) (f g : BoxSite n → ℝ) :
    Integrable (b.mark β f g) (boxHaar n) :=
  (b.mark_continuous β f g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem PairBoundary.mark_nonneg (hn : Even n) (β : ℝ)
    (hf : plusTests f g) (U : BoxGauge n) : 0 ≤ b.mark β f g U := by
  by_cases hu : b.faceProduct β U = 0
  · rw [mark, hu, zero_mul]
  exact mul_nonneg (b.gauge_nonneg β U) ((b.charged hu).plusPair_nonneg hn hf)

end XuGap

#print axioms XuGap.PairBoundary.charged
#print axioms XuGap.PairBoundary.gauge_nonneg
#print axioms XuGap.PairBoundary.vac_formula
#print axioms XuGap.PairBoundary.vac_continuous
#print axioms XuGap.PairBoundary.vac_nonneg
#print axioms XuGap.PairBoundary.partition_eq
#print axioms XuGap.PairBoundary.partition_pos
#print axioms XuGap.PairBoundary.mark_gauge
#print axioms XuGap.PairBoundary.mark_continuous
#print axioms XuGap.PairBoundary.mark_integrable
#print axioms XuGap.PairBoundary.mark_nonneg
