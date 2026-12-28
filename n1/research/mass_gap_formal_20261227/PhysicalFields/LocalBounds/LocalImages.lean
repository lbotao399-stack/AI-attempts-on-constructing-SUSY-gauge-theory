import LocalBounds.PolyImage
import LocalBounds.RigidOffset
import LocalBounds.AverageClosure

/-!
Transport a common time average of a whole word by an actual
rotation and translation. The radius loss is the outer radius of
one real time bump, independently of the length of the word.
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

variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    {R : ℝ} {A : Ops D}


theorem Compose.rigid_average (k : SU2)
    (motion : ∀ x v, m.U x (U v) = U (m.U (spinTest k.val x) v))
    (y : Spacetime) (t : ℝ) (p : H × H) :
    unitPair (rigidIso m U y) (movePair m (t • Continuum.basis 0) p) =
      unitPair (rigidIso m U (y+t • Continuum.basis 0)) p := by
  have a (v : H) :
      m.U (-y) (U (m.U (-(t • Continuum.basis 0)) v)) =
        m.U (-(y+t • Continuum.basis 0)) (U v) := by
    rw [neg_add,m.add,ContinuousLinearMap.mul_apply,
      motion (-(t • Continuum.basis 0)) v,map_neg,turn_time]
  exact Prod.ext (a p.1) (a p.2)

theorem Compose.poly_images (h : preservesBands s U) (k : SU2)
    (motion : ∀ x v, m.U x (U v) = U (m.U (spinTest k.val x) v))
    (vac : U s.Ω = (s.Ω:H)) (turn : turnsFamily F U)
    (y : Spacetime) {t b : ℝ} (ht : |t| ≤ b)
    (hw : LinePoly F g pos (diamond 0 R) true A) :
    unitPair (rigidIso m U y) (movePair m (t • Continuum.basis 0) (vacPair s A))
      ∈ polyPairs g pos F (diamond y (R+b)) := by
  rw [rigid_average k motion]
  let z := y+t • Continuum.basis 0
  have hv : rigidIso m U z s.Ω = (s.Ω:H) := by
    change m.U (-z) (U s.Ω) = (s.Ω:H)
    rw [vac,ground_fixed g]
  obtain ⟨B,hB,eq⟩ := poly_image g pos h (rigid_bands h m z) turn (fun x => z+turnSite k x)
    (rigid_move h k motion z) (fun x u hx => turn_inside ht k y x u hx) hw
  exact ⟨B,hB,intertwined_pair (rigid_bands h m z) hv eq⟩

theorem Compose.local_images (h : preservesBands s U) (k : SU2)
    (motion : ∀ x v, m.U x (U v) = U (m.U (spinTest k.val x) v))
    (vac : U s.Ω = (s.Ω:H)) (turn : turnsFamily F U)
    (y : Spacetime) (b : ContDiffBump (0:ℝ)) (hw : wholeBounds s W M n)
    (hp : ∀ j, LinePoly F g pos (diamond 0 R) true (W j)) :
    (m.U (-y) (U (localColumn g pos (limitPoint m hw) b)),
     m.U (-y) (U (localColumn g pos (oppositePoint (limitPoint m hw)) b)))
      ∈ pairClosure g pos F (diamond y (R+b.rOut)) :=
  pair_averaged g pos hw b (unitPair (rigidIso m U y))
    fun j _ ht => poly_images g pos h k motion vac turn y ht (hp j)

#print axioms XuGap.Compose.rigid_average
#print axioms XuGap.Compose.poly_images
#print axioms XuGap.Compose.local_images
end XuGap
