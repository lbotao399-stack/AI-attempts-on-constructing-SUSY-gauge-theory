import LocalBounds.RigidCore
import LocalBounds.SpinTurns

/-!
Rigid space rotations, translations and a common time offset.
A support in a diamond of radius R stays inside the translated
diamond of radius R+b when the time displacement has size at most b.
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
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable {U : H ≃ₗᵢ[ℂ] H}

open Spectral
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul


def Compose.turnSite (k : SU2) (x : Spacetime) := merge (x 0,rotate k (space x))

theorem Compose.turn_site (k : SU2) (x : Spacetime) : spinTest k.val (turnSite k x) = x := by
  have h : Spectral.split (spinTest k.val (turnSite k x)) = Spectral.split x := by
    rw [turnSite,rotate_test,turn,LinearIsometryEquiv.symm_apply_apply]
    rfl
  simpa only [show ∀ y, merge (Spectral.split y) = y from merge_split] using congrArg merge h

theorem Compose.turn_time (k : SU2) (t : ℝ) : spinTest k.val (t • Continuum.basis 0) = t • Continuum.basis 0 := by
  have eq : turnSite k (t • Continuum.basis 0) = t • Continuum.basis 0 := by
    have ht : space (t • Continuum.basis 0) = 0 := congrArg Prod.snd (time_split t)
    unfold turnSite
    rw [ht,map_zero,← ht]
    exact merge_split _
  simpa only [eq] using turn_site k (t • Continuum.basis 0)

theorem Compose.turn_inside {R b t : ℝ} (ht : |t| ≤ b)
    (k : SU2) (y x : Spacetime) (u : ℝ)
    (h : x + u • Continuum.basis 0 ∈ diamond 0 R) :
    y + t • Continuum.basis 0 + turnSite k x + u • Continuum.basis 0 ∈ diamond y (R+b) := by
  have h0 (a : ℝ) : (a • Continuum.basis 0) 0 = a := congrArg Prod.fst (time_split a)
  have hs (a : ℝ) : space (a • Continuum.basis 0) = 0 := congrArg Prod.snd (time_split a)
  have hx : turnSite k x 0 = x 0 := rfl
  have hy : space (turnSite k x) = rotate k (space x) := (split_merge _).2
  unfold diamond at *
  simp only [mem_setOf_eq,Pi.add_apply,Pi.zero_apply,h0,hx,map_add,hs,hy,
    map_zero,sub_zero,add_zero,add_sub_cancel_left,LinearIsometryEquiv.norm_map] at *
  rw [show y 0 + t + x 0 + u - y 0 = t + (x 0+u) by abel]
  linarith [abs_add_le t (x 0+u)]

def Compose.rigidIso (m : Motion s) (U : H ≃ₗᵢ[ℂ] H) (y : Spacetime) :=
  U.trans (translationIso m y)

theorem Compose.rigid_bands (h : preservesBands s U) (m : Motion s) (y : Spacetime) :
    preservesBands s (rigidIso m U y) := by
  intro d hd v
  exact ((translation_bands m y) d hd (U v)).trans
    (congrArg (translationIso m y) (h d hd v))

theorem Compose.rigid_move (h : preservesBands s U) (k : SU2)
    (motion : ∀ x v, m.U x (U v) = U (m.U (spinTest k.val x) v))
    (y x : Spacetime) (t : ℝ) (v : D) :
    coreIso h (m.move (x+t • Continuum.basis 0) v) =
      m.move (y+turnSite k x+t • Continuum.basis 0) (coreIso (rigid_bands h m y) v) := by
  apply Subtype.ext
  change U (m.U _ v) = m.U (y+turnSite k x+t • Continuum.basis 0) (m.U (-y) (U v))
  rw [← ContinuousLinearMap.mul_apply,← m.add,
    show y + turnSite k x + t • Continuum.basis 0 + -y = turnSite k x + t • Continuum.basis 0 by abel,
    motion,map_add,turn_site,turn_time]

#print axioms XuGap.Compose.turn_site
#print axioms XuGap.Compose.turn_time
#print axioms XuGap.Compose.turn_inside
#print axioms XuGap.Compose.rigid_bands
#print axioms XuGap.Compose.rigid_move
end XuGap
