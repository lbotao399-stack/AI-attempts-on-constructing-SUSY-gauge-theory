import XuGap.PolarAlgebra
import XuGap.PhysicalTimelike
import XuGap.RayMotion

/-!
# The odd variations of the even part at arbitrary translation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : WeylPair) (hu : spinRay u 0 = 1) (he : 0 < E)
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F) (v : V)

omit [CompleteSpace H] in
theorem spinEval_band (U : Fin 2 → H →L[ℂ] H) (B : H →L[ℂ] H) :
    bandAct (spinEval u U) false B = spinEval u (fun i => bandAct (U i) false B) := by
  change rotatedAction (spinEval u U) false B =
    spinEval u (fun i => rotatedAction (U i) false B)
  simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,spinEval,
    add_mul,mul_add,mul_smul_comm,smul_mul_assoc]
  module

omit [CompleteSpace H] in
theorem JointSpectrum.transport_even (S : JointSpectrum H) {Q : H →L[ℂ] H}
    (h : ∀ y, Commute (S.move y) Q) (A : H →L[ℂ] H) (x : Momentum) :
    S.transport x (bandAct Q false A) = bandAct Q false (S.transport x A) := by
  change S.transport x (rotatedAction Q false A) = rotatedAction Q false (S.transport x A)
  simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,map_smul,map_sub,
    S.transport_left (fun y => (h y).symm),S.transport_right (fun y => (h y).symm)]

theorem MultipletLabels.shift_part (p : Bool) (he : 0 < E) (x : Momentum) :
    S.fullShift E x (a.part E p v) = S.transport x (a.part E p v) := by
  rw [S.fullShift_apply he.le,compressed,show S.cut E * a.part E p v * S.cut E = a.part E p v from
    physicalPoint_nested (X.fields.form (a.label p v)) le_rfl _]

include he in
theorem MultipletLabels.polar_Q (x : Momentum) :
    bandAct (X.rayQ u E) false (S.fullShift E x (a.part E false v)) =
      S.fullShift E x (a.part E true (spinEval u (fun i => F.Q i v))) := by
  rw [a.shift_part _ _ he,a.shift_part _ _ he,
    ← S.transport_even (fun y => (X.polar_move u he y).1),ContinuumSector.rayQ,spinEval_band]
  have h (i) : a.part E true (F.Q i v) =
      bandAct (X.fields.susy.bandQ X.energy i E) false (a.part E false v) :=
    (a.actions he.le).Q i v false
  simp only [spinEval,map_add,map_smul,h]

include he in
theorem MultipletLabels.polar_bar (x : Momentum) :
    bandAct (X.rayBar u E) false (S.fullShift E x (a.part E false v)) =
      S.fullShift E x (a.part E true (spinEval (conj u) (fun i => F.bar i v))) := by
  rw [a.shift_part _ _ he,a.shift_part _ _ he,
    ← S.transport_even (fun y => (X.polar_move u he y).2),ContinuumSector.rayBar,spinEval_band]
  have h (i) : a.part E true (F.bar i v) =
      bandAct (X.fields.susy.bandBar X.energy i E) false (a.part E false v) :=
    (a.actions he.le).bar i v false
  simp only [spinEval,map_add,map_smul,h]

omit [CompleteSpace H] in
theorem JointSpectrum.polar_derivative (S : JointSpectrum H) (he : 0 < E)
    (B : H →L[ℂ] H) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => S.fullShift E y B)
      (translationAction (rayMomentum S E u) (S.fullShift E x B)) x (spinRay u) := by
  have h := (rayMultiplier_symbol E u).derivative B S x
  have k : S.moving B E 1 = fun y => S.fullShift E y B := by
    funext y
    rw [JointSpectrum.moving,one_smul,S.fullShift_apply he.le]
  rw [k,S.ray_read] at h
  exact h

#print axioms XuGap.spinEval_band
#print axioms XuGap.JointSpectrum.transport_even
#print axioms XuGap.MultipletLabels.shift_part
#print axioms XuGap.MultipletLabels.polar_Q
#print axioms XuGap.MultipletLabels.polar_bar
#print axioms XuGap.JointSpectrum.polar_derivative

end XuGap
