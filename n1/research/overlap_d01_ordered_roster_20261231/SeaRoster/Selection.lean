import SeaRoster.Account

/-! A selector can depend jointly on every height and can vary from record to record. -/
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
structure Selection (d : ℕ) where
  rows : Profile U (2*d) → Fin (2*d) → Row r.geometry.n
  fromFrame : ∀ p i, FromFrame I F (rows p i)
  coeff : Profile U (2*d) → ℂ
  unit : ∀ p, ‖coeff p‖ ≤ 1

variable (P : Selection r U I F d)

def term (p : Profile U (2*d)) (m : ℝ) := P.coeff p * atomAt r U (P.rows p) p m

def rawTotal (b : ℝ) (s : ℕ) (m : ℝ) := ∑ p ∈ band r U b d s, term r U I F P p m

include ht hu in
theorem term_path (p : Profile U (2*d)) :
    PathBound t (ceilingAt r U I F t p) (1+3*d) (term r U I F P p) :=
  masked_path r U I F ht hu _ p (P.fromFrame p) _ (P.unit p)

include ht hu in
theorem total_path (b : ℝ) (s : ℕ) :
    PathBound t (tab r U I F t b d s) (1+3*d) (rawTotal r U I F P b s) :=
  series _ (term r U I F P) (ceilingAt r U I F t) (by positivity)
    (fun p _ => term_path r U I F ht hu P p)

def unchanged (f : Fin (2*d) → Row r.geometry.n) (e : ∀ i, FromFrame I F (f i)) :
    Selection r U I F d where
  rows := fun _ => f
  fromFrame := fun _ => e
  coeff := fun _ => 1
  unit := fun _ => by simp

theorem exact_total (f : Fin (2*d) → Row r.geometry.n) (e : ∀ i, FromFrame I F (f i)) (m : ℝ) :
    rawTotal r U I F (unchanged r U I F f e) b 0 m =
      (gaugeDensity r.beta U : ℂ) * fieldWord U m (2*d) f := by
  rw [rawTotal,band_all]
  simp only [term,unchanged,one_mul,atomAt,← Finset.mul_sum,complete]

#print axioms XuGap.SeaRoster.Selection
#print axioms XuGap.SeaRoster.term
#print axioms XuGap.SeaRoster.rawTotal
#print axioms XuGap.SeaRoster.term_path
#print axioms XuGap.SeaRoster.total_path
#print axioms XuGap.SeaRoster.unchanged
#print axioms XuGap.SeaRoster.exact_total

end XuGap.SeaRoster
