import SorChange
import SorSplit

/-!
# Separate changes of variables for the four independent coordinates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {r d : ℝ} {w : Window} {m : ℕ}

theorem flip_moved (r d : ℝ) (x : E4) :
    FieldNodes.flip (r • (x + d • e0)) = r • (FieldNodes.flip x + (-d) • e0) := by
  have e (y : E4) : FieldNodes.flip y = flipE y := rfl
  have z : flipE e0 = -e0 := by
    change FieldNodes.flip e0 = -e0
    have a : e0 0 = 1 := by simp [e0]
    rw [FieldNodes.flip,a,mul_one,two_smul]
    abel
  rw [e,e,map_smul,map_add,map_smul,z,smul_neg,neg_smul]

theorem positions_two (r : ℝ) (x y : E4) :
    joined (lone r x) (lone r y) = ![r • FieldNodes.flip x, r • y] := by
  have h := flip_moved r 0 x
  simp only [neg_zero,zero_smul,add_zero] at h
  funext i
  fin_cases i
  · exact h
  · rfl

theorem positions_four (r d : ℝ) (x y u v : E4) :
    joined (pairAt r d x y) (pairAt r d u v) =
      ![r • (FieldNodes.flip y + (-d) • e0),r • (x + (-d) • e0),
        r • (FieldNodes.flip u + d • e0),r • (v + d • e0)] := by
  funext i
  fin_cases i
  · exact flip_moved r d y
  · change FieldNodes.flip (r • (FieldNodes.flip x + d • e0)) = r • (x + (-d) • e0)
    rw [flip_moved,flip_flip]
  · rfl
  · rfl

theorem scaled_two (hr : 0 < r) {F : (Fin 2 → E4) → ℂ} (h : Integrable F) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ z, F z) = ∫ x, ∫ y, factor r * F (joined (lone r x) (lone r y)) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  rw [split_two h,reflected_integral hr 0]
  apply integral_congr_ae
  filter_upwards with x
  rw [forward_integral hr 0,← integral_const_mul]
  simp only [positions_two,factor,Complex.conj_ofReal,zero_smul,add_zero,mul_assoc]

theorem scaled_four (hr : 0 < r) (d : ℝ) {F : (Fin 4 → E4) → ℂ} (h : Integrable F) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ z, F z) = ∫ x, ∫ y, ∫ u, ∫ v,
    conj (factor r) * (factor r * F (joined (pairAt r d x y) (pairAt r d u v))) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  rw [split_four h,forward_integral hr (-d)]
  apply integral_congr_ae
  filter_upwards with x
  rw [reflected_integral hr (-d),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [reflected_integral hr d,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [forward_integral hr d,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  simp only [positions_four,factor,map_mul,Complex.conj_ofReal,mul_assoc]

#print axioms SmoothProfiles.flip_moved
#print axioms SmoothProfiles.positions_two
#print axioms SmoothProfiles.positions_four
#print axioms SmoothProfiles.scaled_two
#print axioms SmoothProfiles.scaled_four
end SmoothProfiles
