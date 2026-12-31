import ChargeLimit.CharacterFields
import ChargeLimit.JointMeasure

/-! The vacuum law constructed by the Gelfand transform. It recovers
every original word and the second moment of every formal sum. -/
noncomputable section
open Paper MeasureTheory WeakDual
open scoped InnerProductSpace
namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W)

lemma continuous_value (w : Word) : Continuous (fun φ => F.value φ w) :=
  F.joint.continuous (F.joint.element w)

variable [MeasurableSpace F.Point] [BorelSpace F.Point]

def law : Measure F.Point := F.joint.measure (omega W)

instance : IsFiniteMeasure F.law := by unfold law; infer_instance

lemma probability (h : ‖T.vacuum‖ = 1) : IsProbabilityMeasure F.law :=
  F.joint.probability _ h

theorem mean : WordMean F.law F.value (vacuumNumber (kinBase W)) := by
  intro w
  refine ⟨F.joint.integrable (omega W) (F.joint.element w),?_⟩
  have he := F.joint.integral (omega W) (F.joint.element w)
  refine he.trans ?_
  change ⟪omega W,F.matrix w (omega W)⟫_ℂ = _
  rw [matrix_vacuum,projectedWord,project,(translations W).inner_P]
  rfl

theorem second (v : Formal) :
    (∫ φ, ‖readSum (F.value φ) v‖^2 ∂(F.law)) = fixedSquare (vacuumNumber (kinBase W)) v := by
  simp_rw [← F.package_read]
  rw [all_projections W]
  exact (F.joint.square (omega W) (F.package v)).trans (by
    rw [package_val,symbol_apply,lift_vacuum])

theorem moment_square (w : Word) :
    Integrable (fun φ => ‖F.value φ w‖^2) F.law ∧
    (∫ φ, ‖F.value φ w‖^2 ∂(F.law)) = fixedSquare (vacuumNumber (kinBase W)) (ket w) := by
  refine ⟨((F.continuous_value w).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),?_⟩
  simpa only [read_ket] using F.second (ket w)

end ChargeLimit.Vacua.Family
