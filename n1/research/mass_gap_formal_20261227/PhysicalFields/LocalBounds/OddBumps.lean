import LocalBounds.PointBox
import LocalBounds.ActualLocal

/-!
# Anticommutation of two time-averaged polynomial approximants

The two spatial points and their two time integration variables are
kept separate. The spatial margin includes both time radii.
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

theorem Compose.bump_adjoint (P : Point s) (b : ContDiffBump (0:ℝ)) (x : Spacetime) :
    (lineOperator g pos P (timeBump b) x).dagger =
      lineOperator g pos (oppositePoint P) (timeBump b) x := by
  have eq : Chart.conjugateTest (timeBump b) = timeBump b := by
    ext t
    rw [Chart.conjugate_value]
    exact Complex.conj_ofReal _
  have ha := Chart.pair (Chart.line x) g pos (A:=P) (B:=oppositePoint P)
    (fun _ _ => rfl) (timeBump b)
  rw [eq] at ha
  exact Subtype.ext ((lineOperator g pos P (timeBump b) x).pair.unique ha)

theorem Compose.adjoint_weak (h : cutGrowth s A M n) (x : Spacetime)
    (p : TimeTest) (u v : D) :
    ⟪u,(Temporal.atPoint g pos (oppositePoint (actualPoint h)) x).smear p v⟫_ℂ =
      ∫ t, p t * ⟪u,(translateOp m (x+t • basis 0) A.dagger).act v⟫_ℂ := by
  change ⟪u,(Chart.line x).smear g pos (oppositePoint (actualPoint h)) p v⟫_ℂ = _
  rw [Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  rw [Point.regular_dual (A:=actualPoint h) (fun _ _ => rfl),actual_regular m,
    inner_conj_symm,A.pair,translate_form]
  rfl

theorem Compose.bumps_separated (hL : spatialAxes L) {X Y : Spatial}
    (sep : (R+b.rOut)+(R+b.rOut) < ‖Y-X‖)
    {u v : ℝ} (hu : timeBump b u ≠ 0) (hv : timeBump b v ≠ 0) :
    Apart (diamond (L X+u • basis 0) R) (diamond (L Y+v • basis 0) R) := by
  have small (a : ℝ) (h : timeBump b a ≠ 0) : |a| < b.rOut := by
    have hz : a ∈ Function.support (b.normed volume) := by
      intro k
      apply h
      change (b.normed volume a : ℂ) = 0
      rw [k,Complex.ofReal_zero]
    rwa [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hz
  have hs : space (basis 0) = 0 := by
    ext i
    change (basis 0) i.succ = 0
    simp [basis]
  apply diamonds_spacelike
  have h₀ (z : Spatial) (a : ℝ) : (L z + a • basis 0) 0 = a := by simp [hL.1,basis]
  rw [h₀,h₀,map_add,map_add,map_smul,map_smul,hs,smul_zero,smul_zero,add_zero,add_zero,
    ← map_sub,← map_sub,hL.2,norm_sub_rev]
  linarith [small u hu,small v hv,abs_sub u v]

theorem Compose.odd_bumps (loc : F.Local g pos t) (hL : spatialAxes L)
    (hp : LinePoly F g pos (diamond 0 R) true A) (h : cutGrowth s A M n)
    {X Y : Spatial} (sep : (R+b.rOut)+(R+b.rOut) < ‖Y-X‖) :
    let U := lineOperator g pos (actualPoint h) (timeBump b) (L X)
    let V := lineOperator g pos (actualPoint h) (timeBump b) (L Y)
    U.dagger * V = gradePhase true true • (V * U.dagger) := by
  dsimp only
  rw [bump_adjoint]
  have flip {U V : Module.End ℂ D} (e : U * V = gradePhase true true • (V * U)) :
      V * U = gradePhase true true • (U * V) := by
    rw [e,smul_smul,show gradePhase true true * gradePhase true true = 1 by
      simp [gradePhase],one_smul]
  apply Subtype.ext
  apply time_integral_commute (timeBump b) _ _ (time_core_pair g pos _ _ _)
    (adjoint_weak g pos h (L X) _)
  intro u hu
  apply flip
  apply time_integral_commute (timeBump b) _ _ ⟨_,(translateOp m (L X+u • basis 0) A.dagger).pair⟩
    (actual_weak g pos h (L Y) _)
  intro v hv
  apply flip
  exact congrArg Ops.act (poly_local g pos loc (diamond_open _ _) (diamond_open _ _)
    (bumps_separated hL sep hu hv) (shift_diamond g pos (poly_dagger g pos hp) _)
    (shift_diamond g pos hp _))

#print axioms XuGap.Compose.bump_adjoint
#print axioms XuGap.Compose.adjoint_weak
#print axioms XuGap.Compose.bumps_separated
#print axioms XuGap.Compose.odd_bumps
end XuGap
