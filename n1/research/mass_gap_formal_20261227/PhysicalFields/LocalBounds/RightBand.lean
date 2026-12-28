import LocalBounds.ShiftPoly
import XuGap.OddBox

/-!
# The spatial anticommutation band of an actual local odd polynomial

Both columns use the very same input projection. The spatial coordinate
system can be any linear isometry at time zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {b : ContDiffBump (0:ℝ)} {a c : Λ} {x y : Spacetime} {R : ℝ}
    {L : Spatial →L[ℝ] Spacetime}

def Compose.spatialAxes (L : Spatial →L[ℝ] Spacetime) : Prop :=
  (∀ x, L x 0 = 0) ∧ (∀ x, ‖space (L x)‖ = ‖x‖)

theorem Compose.axes_apart (h : spatialAxes L) {u v : Spatial}
    (sep : R+R < ‖v-u‖) : Apart (diamond (L u) R) (diamond (L v) R) := by
  apply diamonds_spacelike
  rw [h.1,h.1,sub_zero,abs_zero,add_zero,← map_sub,← map_sub,h.2,norm_sub_rev]
  exact sep

def Compose.rightBand (m : Motion s) (he : 0 ≤ e) (R : ℝ) (L : Spatial →L[ℝ] Spacetime)
    (A : Ops D)
    (locality : ∀ x y, R < ‖y-x‖ → ∀ v, ⟪s.right he (translateOp m (L x) A) v,
      s.right he (translateOp m (L y) A) v⟫_ℂ + ⟪s.right he (translateOp m (L y) A.dagger) v,
      s.right he (translateOp m (L x) A.dagger) v⟫_ℂ = 0) :
    OddBand H R ‖s.right he A‖ ‖s.right he A.dagger‖ where
  A x := s.right he (translateOp m (L x) A)
  B x := s.right he (translateOp m (L x) A.dagger)
  contA := right_move_cont m he A L
  contB := right_move_cont m he A.dagger L
  boundA x := right_move_bound m he A (L x)
  boundB x := right_move_bound m he A.dagger (L x)
  locality := locality

theorem Compose.polynomial_columns (loc : F.Local g pos t) (he : 0 ≤ e)
    (hL : spatialAxes L) (ha : LinePoly F g pos (diamond 0 R) true A)
    (x y : Spatial) (sep : R+R < ‖y-x‖) (v : H) :
    ⟪s.right he (translateOp m (L x) A) v,s.right he (translateOp m (L y) A) v⟫_ℂ +
    ⟪s.right he (translateOp m (L y) A.dagger) v,s.right he (translateOp m (L x) A.dagger) v⟫_ℂ = 0 := by
  have h := right_odd_pair g pos loc he (diamond_open _ _) (diamond_open _ _) (axes_apart hL sep)
    (shift_diamond g pos ha (L x)) (shift_diamond g pos ha (L y)) v
  simpa only [translateOp,pull_adjoint] using h

theorem Compose.polynomial_box (loc : F.Local g pos t) (he : 0 ≤ e)
    (hL : spatialAxes L) (ha : LinePoly F g pos (diamond 0 R) true A)
    (f : 𝓢(Spatial, ℂ)) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) (p : Spatial) (v : H) :
    ‖∫ x, boxKernel f d p x • s.right he (translateOp m (L x) A) v‖ ≤
      oddConstant (R+R) ‖s.right he A‖ ‖s.right he A.dagger‖ f * Real.sqrt (d 0 * d 1 * d 2) * ‖v‖ :=
  (rightBand m he _ L A (polynomial_columns g pos loc he hL ha)).box f hd p v

#print axioms XuGap.Compose.axes_apart
#print axioms XuGap.Compose.polynomial_columns
#print axioms XuGap.Compose.polynomial_box
end XuGap
