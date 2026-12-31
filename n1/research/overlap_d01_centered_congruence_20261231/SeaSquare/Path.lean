import SeaSquare.Endpoint
import SeaSquare.Price

/-! Separate the vacuum once and use the continuous endpoint for an admissible height tuple. -/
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
variable {t D b : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (f : Fin (2*d) → Row r.geometry.n) (p : Profile U (2*d))
variable (a : gaugeDensity r.beta U ≠ 0) (fit : Fits p)
def atom (m : ℝ) := (gaugeDensity r.beta U:ℂ) * packet f p m

def rawK (t : ℝ) := density r t U * majorant (tollK t) d f p

include ht hu in
theorem rawK_nn : 0 ≤ rawK r U f p t :=
  mul_nonneg (density_nn r U ht hu) (majorant_nn (tollK_nn t) d f p)

include ht hu a in
theorem packet_path :
    PathBound t (rawK r U f p t) (1+movement (ticket t) p) (atom r U f p) := by
  have ax : Active r.beta U t := ⟨a,ht,hu⟩
  by_cases h : Fits p
  · have v := ActualU2ChargeOrientation.actual_pointwise_massive_positive
      r.geometry r.beta U a t ht hu
    have g := multiplier (gaugeDensity r.beta U : ℂ) (show ‖(gaugeDensity r.beta U : ℂ)‖ ≤
      gaugeDensity r.beta U by rw [Complex.norm_real,Real.norm_of_nonneg (gauge_density_nonnegative _ _)]) t
    have z := prod_path g (prod_path (spare_path a p ht.le) (rays_path ax f p))
    rw [← mul_assoc (spare p t),factor ax p h v.le,← mul_assoc,zero_add] at z
    refine extend_path z ?_
    intro m hm
    unfold atom
    rcases hm.1.eq_or_lt with e|e
    · subst m
      rw [endpoint r U f p a h]
    rw [positive r U f p a h e (hm.2.trans hu)]
  exact blank (rawK_nn r U ht hu f p)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => ticket_nn ax _))
    (fun _ => by rw [atom,packet,overfull _ p h,mul_zero])

#print axioms XuGap.SeaSquare.atom
#print axioms XuGap.SeaSquare.rawK
#print axioms XuGap.SeaSquare.rawK_nn
#print axioms XuGap.SeaSquare.packet_path

end XuGap.SeaSquare
