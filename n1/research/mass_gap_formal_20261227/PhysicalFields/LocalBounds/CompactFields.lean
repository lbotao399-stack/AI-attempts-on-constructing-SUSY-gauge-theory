import LocalBounds.FrameSmear
/-!
# Primary compact-field labels at a probe

All four are equalities of single smeared actions on the same core.
There is no relation imposed on products, translated or restricted fields,
or projected blocks. The scalar label is centered by a spacetime constant.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "EndD" => Module.End ℂ D

def Compose.scalarTest (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (v : ℂ) (f : hookTests.compact) : EndD :=
  (M.fz (encode f)).scalar - (v * ∫ x, (hookTests.val f x : ℂ)) • 1

def Compose.offsetTest (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (w : Momentum) (z : Z) (f : hookTests.compact) : EndD :=
  offsetField (M.fz (encode f)) z (coordinates w)

def Compose.compactFields (M : PointMultiplet q.physical V τ) (R : SU2 →* (V ≃ₗ[ℂ] V))
    (encode : Hook.S → τ) (v : ℂ) (ℓ : Fin 4 → Λ) (hz : det z (perp z) = 1)
    (w : Momentum) : Prop :=
  ∀ f : hookTests.compact,
    (F.read g q.positive hookTests (ℓ 0) f).act = scalarTest M encode v f ∧
    (F.read g q.positive hookTests (ℓ 1) f).act = nullField (M.fz (encode f)) z ∧
    (F.read g q.positive hookTests (ℓ 2) f).act = offsetTest M encode w z f ∧
    (F.read g q.positive hookTests (ℓ 3) f).act =
      offsetPrimitive (M.fz (encode f)) z (perp z)
        (M.smear (encode f) false (R (spinTurn z hz) M.Bstar)) (coordinates w)

variable {hz : det z (perp z) = 1}

theorem Compose.compact_descent (rot : pointRotations M R)
    (h : compactFields M R encode v ℓ hz w) :
    testRelations hookTests F q ℓ z w := by
  intro f
  apply actual_relations q
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h f
  exact center_relations (point_frame M rot hz (encode f) (coordinates w))
    (v * ∫ x, (hookTests.val f x : ℂ)) h₀ h₁ h₂ h₃

def Compose.compactSite (rot : pointRotations M R)
    (h : compactFields M R encode v ℓ hz w) :=
  testSite (compact_descent rot h) v

theorem Compose.compact_components (rot : pointRotations M R)
    (h : compactFields M R encode v ℓ hz w) :
    siteComponents F ℓ v (compactSite rot h) :=
  test_components (compact_descent rot h) v

theorem Compose.compact_motion (loc : F.Local g q.positive hookTests)
    (rot : pointRotations M R) (h : compactFields M R encode v ℓ hz w)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) :
    (∀ j, weakSite (OpH) v (compactSite rot h j)) ∧
    timeSites s.pieces v (compactSite rot h) (compactSite rot h) :=
  test_motion loc (compact_descent rot h) hw hu v

#print axioms XuGap.Compose.compact_descent
#print axioms XuGap.Compose.compact_components
#print axioms XuGap.Compose.compact_motion
end XuGap
