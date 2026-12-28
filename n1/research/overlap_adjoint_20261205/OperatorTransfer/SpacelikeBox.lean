import LocalColumns
import LocalBounds.LineLocal
import LocalBounds.OddLocal
import LocalBounds.Space

/-!
# Translating a local polynomial and separating its two supports

All diamonds in the locality hypothesis are in the original spacetime
coordinates. The box is integrated in the orthonormal spatial frame.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {p : Bool} {A : Ops D} {W : ℕ → Ops D}
    {M R : ℝ} {d : ℕ}
    (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

theorem shift_poly {O O' : Set Spacetime}
    (h : LinePoly F g pos O p A) {x : Spacetime}
    (inside : ∀ z ∈ O, z+x ∈ O') : LinePoly F g pos O' p (shifted m x A) := by
  induction h with
  | read i z f hi =>
    rw [line_shift g pos (F.point i) z x f (C := lineOperator g pos (F.point i) f (z+x)) rfl rfl]
    exact .read _ _ _ fun u hu => by rw [add_right_comm]; exact inside _ (hi u hu)
  | zero p =>
    simp only [shifted,mul_zero,zero_mul]
    exact .zero _
  | add _ _ ha hb =>
    simp only [shifted,mul_add,add_mul]
    exact .add ha hb
  | scale c _ ha =>
    simp only [shifted,mul_smul_comm,smul_mul_assoc]
    exact .scale _ ha
  | prod _ _ ha hb =>
    rw [shifted_product]
    exact .prod ha hb

theorem shift_diamond (x : Spacetime) (h : LinePoly F g pos (diamond 0 R) p A) :
    LinePoly F g pos (diamond x R) p (shifted m x A) := by
  apply shift_poly g pos h
  intro z hz
  simpa [diamond] using hz

theorem space_frame (y : Spatial) : space (merge (0,y)) = y := by ext i; rfl

theorem space_time : space (basis 0) = 0 := by
  ext i
  change basis 0 i.succ = 0
  simp [basis]

theorem spacelike (hr : 0 < r) (T : Spatial ≃ₗᵢ[ℝ] Spatial) {z y : Spatial}
    (sep : 2*(R+1) < ‖y-z‖) {a b : ℝ} (ha : |a| < 1/4) (hb : |b| < 1/4) :
    Apart (diamond (r • (merge (0,T z) + a • basis 0)) (r*R))
      (diamond (r • (merge (0,T y) + b • basis 0)) (r*R)) := by
  apply diamonds_spacelike
  have time (t : ℝ) (v : Spatial) :
      (r • (merge (0,T v) + t • basis 0)) 0 = r*t := by
    have h : merge (0,T v) 0 = 0 := rfl
    simp [h,basis]
  simp only [time,map_smul,map_add,space_frame,space_time,smul_zero,add_zero]
  rw [← smul_sub,← map_sub,norm_smul,T.norm_map,norm_sub_rev,Real.norm_of_nonneg hr.le,
    ← mul_sub,abs_mul,abs_of_pos hr,← mul_add,← mul_add]
  apply mul_lt_mul_of_pos_left _ hr
  linarith [abs_sub a b]

theorem apart_at_zero (T : Spatial ≃ₗᵢ[ℝ] Spatial) {z y : Spatial} (sep : (1:ℝ) < ‖y-z‖) :
    Apart (diamond (merge (0,T z)) outerTime.rOut) (diamond (merge (0,T y)) outerTime.rOut) := by
  apply diamonds_spacelike
  rw [space_frame,space_frame,← map_sub,T.norm_map,norm_sub_rev]
  change (1:ℝ)/8 + 1/8 + |0-0| < _
  norm_num
  linarith

#print axioms XuGap.EnergyUnits.shift_poly
#print axioms XuGap.EnergyUnits.shift_diamond
#print axioms XuGap.EnergyUnits.space_frame
#print axioms XuGap.EnergyUnits.space_time
#print axioms XuGap.EnergyUnits.spacelike
#print axioms XuGap.EnergyUnits.apart_at_zero
end EnergyUnits
end XuGap
