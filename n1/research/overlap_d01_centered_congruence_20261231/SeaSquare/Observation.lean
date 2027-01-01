import SeaSquare.Cap
import SeaSquare.Span

/-! The signed positive reading has a fixed evaluation on the whole interval. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
variable (P : Selection r U I F d)

def pick (p : Profile U (2*d)) (m : ℝ) := P.coeff p * atom r U (P.rows p) p m

def totalK (b : ℝ) (s : ℕ) (m : ℝ) := ∑ p ∈ band r U b d s, pick r U I F P p m

include ht hu in
theorem identified (b : ℝ) (s : ℕ) :
    totalK r U I F P b s t = centeredSigned r U I F P t b s := by
  rw [totalK,centeredSigned,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases a : gaugeDensity r.beta U = 0
  · simp [pick,atom,density,a]
  have v : Active r.beta U t := ⟨a,ht,hu⟩
  rw [pick,atom,packet_eq v,density,Complex.ofReal_mul,real_vacuum U a]
  ring

theorem original (f : Fin (2*d) → Row r.geometry.n) (e : ∀ i, FromFrame I F (f i)) (b m : ℝ) :
    totalK r U I F (unchanged r U I F f e) b 0 m =
      (gaugeDensity r.beta U:ℂ) * fieldWord U m (2*d) (liftRow U ∘ f) := by
  rw [totalK,band_all]
  simp only [pick,SeaRoster.unchanged,one_mul,atom,← Finset.mul_sum,packet_all]

variable (G : Selection r U I F (d+2))

include ht hu hb in
theorem chosen (p : Profile U (2*(d+2))) (h : p ∈ band r U b (d+2) d) :
    PathBound t (allowanceAt I r U F t p) (1+surcharge d t b) (pick r U I F G p) := by
  have e := prod_path (multiplier _ (G.unit p) t)
    (frame_path I r U F ht hu hb _ (G.fromFrame p) p h)
  rwa [one_mul,zero_add] at e

include ht hu hb in
theorem band_total :
    PathBound t (centerTab r U I F t b (d+2) d) (1+surcharge d t b)
      (totalK r U I F G b d) := by
  rw [centerTab,Finset.mul_sum]
  exact series _ (pick r U I F G) (allowanceAt I r U F t)
    (add_nonneg zero_le_one (surcharge_nn d ht.le hb)) (chosen r U I F ht hu hb G)

#print axioms XuGap.SeaSquare.pick
#print axioms XuGap.SeaSquare.totalK
#print axioms XuGap.SeaSquare.identified
#print axioms XuGap.SeaSquare.original
#print axioms XuGap.SeaSquare.chosen
#print axioms XuGap.SeaSquare.band_total

end XuGap.SeaSquare
