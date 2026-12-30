import OsTranslate

/-! The OS word shifts are injective and commute with the spatial action. -/
noncomputable section
open scoped NNReal
open GoT OsReflection
namespace SlabGluing
variable {L : Type} {R : Alphabet L} {M : Motion R} {P : tangent → Word R → Word R}
variable {C : ℝ≥0 → Word R → Word R}

theorem injective (m : Moved M P C) (t : ℝ≥0) : Function.Injective (C t) := by
  intro i j h
  have q := congrArg (fun w => OsReflection.translate M (-time t) (w : Word R).val) h
  simp only [m.2,add_shift,neg_add_cancel,zero_shift] at q
  exact Subtype.ext q

theorem mixed (m : Moved M P C) (x : tangent) (t : ℝ≥0) (i : Word R) :
    P x (C t i) = C t (P x i) := by
  apply Subtype.ext
  rw [m.1,m.2,m.2,m.1,add_shift,add_shift,add_comm]

#print axioms SlabGluing.injective
#print axioms SlabGluing.mixed
end SlabGluing
