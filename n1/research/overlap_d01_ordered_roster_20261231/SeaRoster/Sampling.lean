import SeaRoster.Selection

/-! Independent meshes for every atom may be chosen after the history and spectral labels. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
variable (P : Selection r U I F d)
def sample (q : Profile U (2*d) → Walk t) (p : Profile U (2*d)) :=
  max ‖term r U I F P p ((q p).atMass 0)‖
    (bothLengths r (term r U I F P p) (q p).size (q p).atMass / (2+3*d))

def sampledSum (b : ℝ) (s : ℕ) (q : Profile U (2*d) → Walk t) :=
  ∑ p ∈ band r U b d s, sample r U I F P q p

include ht hu in
theorem sample_bound (q : Profile U (2*d) → Walk t) (p : Profile U (2*d)) :
    sample r U I F P q p ≤ ceilingAt r U I F t p := by
  have h := term_path r U I F ht hu P p
  apply max_le
  · exact h.size _ ⟨(q p).start,((q p).sorted (Nat.zero_le _)).trans (q p).stop⟩
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ) + 3*d)]
  exact (both r h ht hu _ _ (q p).sorted (q p).start (q p).stop).trans_eq (by ring)

include ht hu in
theorem sampled_bound (b : ℝ) (s : ℕ) (q : Profile U (2*d) → Walk t) :
    sampledSum r U I F P b s q ≤ tab r U I F t b d s :=
  Finset.sum_le_sum fun p _ => sample_bound r U I F ht hu P q p

def greatest (t b : ℝ) (j s : ℕ) : ENNReal :=
  ⨆ G : Selection r U I F j, ⨆ q : Profile U (2*j) → Walk t,
    ENNReal.ofReal (sampledSum r U I F G b s q)

include ht hu in
theorem greatest_bound (b : ℝ) (j s : ℕ) :
    greatest r U I F t b j s ≤ ENNReal.ofReal (tab r U I F t b j s) :=
  iSup_le fun G => iSup_le fun q =>
    ENNReal.ofReal_le_ofReal (sampled_bound r U I F ht hu G b s q)

#print axioms XuGap.SeaRoster.sample
#print axioms XuGap.SeaRoster.sampledSum
#print axioms XuGap.SeaRoster.sample_bound
#print axioms XuGap.SeaRoster.sampled_bound
#print axioms XuGap.SeaRoster.greatest
#print axioms XuGap.SeaRoster.greatest_bound

end XuGap.SeaRoster
