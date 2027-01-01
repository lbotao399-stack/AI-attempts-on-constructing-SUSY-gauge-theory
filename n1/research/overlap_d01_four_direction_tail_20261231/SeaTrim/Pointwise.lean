import SeaTrim.BaseCost
import SeaTrim.Freeze
import SeaTrim.Orthogonal
import SeaTrim.Transfer

/-! The bound is simultaneous over the signed choices in the fixed roster and holds at the original zero mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaSquare
variable (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
variable (H R : ι → Row r.geometry.n) (h : Split I F H R 4 U)
variable (s : ℕ) (P : Selection r U I F (s+2)) {a : ℝ} (ha : 0 < a)

include ht hu h ha in
theorem projected (b : ℝ) (j : ℕ) :
    PathBound t (density r t U * matchCount (s+2) *
      (fee s a * action r I F U t^2 * action r I R U t^s)) (turns (s+2))
      (totalK r U I F P b j) := by
  let V := family r U I F H R P b j
  have w : V 1 = totalK r U I F P b j := at_one r U I F H R P h.1 b j
  have e : 0 ≤ density r t U * matchCount (s+2) :=
    mul_nonneg (density_nn r U ht hu) (matchCount_pos _).le
  obtain ⟨S,u,v⟩ := h.2.2
  rw [← w]
  apply trim s ha e (action_nn r U I F t) (V:=V)
    (family_reverse r U I F H R P u v b j) _ _ (action_nn r U I R t)
  · rw [w]
    exact complete_bound r U I F ht hu P b j
  intro z
  refine inflate (complete_bound r U I (warp H R z) ht hu (deformed r U I F H R P z) b j) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (action_nn r U I (warp H R z) t)
    (action_le I r U F H R h z) _) e

def price (s : ℕ) (a D : ℝ) := fee s a * matchCount (s+2) * D

include ha h ht hu cap in
theorem paid (b : ℝ) (j : ℕ) :
    PathBound t (price s a D * (SeaIsotropy.aggregate r I F t U * action r I R U t^s))
      (turns (s+2)) (totalK r U I F P b j) := by
  refine inflate (projected r U I F ht hu H R h s P ha b j) ?_
  have v := mul_le_mul_of_nonneg_right (centered_square r U I F ht hu cap)
    (mul_nonneg (mul_nonneg (fee_nn s ha) (matchCount_pos (s+2)).le)
      (pow_nonneg (action_nn r U I R t) s))
  unfold price
  convert v using 1 <;> ring

#print axioms XuGap.SeaTrim.projected
#print axioms XuGap.SeaTrim.price
#print axioms XuGap.SeaTrim.paid

end XuGap.SeaTrim
