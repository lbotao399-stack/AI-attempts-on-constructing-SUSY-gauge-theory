import TargetBareDifferences.Symmetries

/-! Original rotation and adjoint laws, including the signed Jacobian on the unmeasured label. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

variable {A B : SL2} {M : Mat} {F : End}

def commutesStar (F : End) :=
  ∀ v w, BareReflected v w → BareReflected (F v) (F w)

theorem respects_turn (ht : Turns A B (M.map Int.cast)) :
    CommutesAt A B F ↔ respects M (rot M A B) F := by
  constructor
  · intro h v w e
    exact (turn_iff ht _ _).mp (h v w ((turn_iff ht _ _).mpr e))
  · intro h v w e
    exact (turn_iff ht _ _).mpr (h ((turn_iff ht _ _).mp e))

theorem respects_star {τ : BareAdjoint.Anti} (h : IsAdjoint τ) :
    commutesStar F ↔ respects flipMatrix τ.toAddMonoidHom F := by
  constructor
  · intro k v w e
    exact (reflection_iff h _ _).mp (k v w ((reflection_iff h _ _).mpr e))
  · intro k v w e
    exact (reflection_iff h _ _).mpr (k ((reflection_iff h _ _).mp e))

theorem turns (k : ℕ) (r : ℝ) (h : RightAngle A B) (hf : CommutesAt A B F) :
    CommutesAt A B (fixed k r F) := by
  obtain ⟨M,t,_⟩ := angleMatrix A B h
  obtain ⟨g⟩ := from_turn h t
  exact (respects_turn t).mpr (moved_fixed g (rotate_ok M A B) k r ((respects_turn t).mp hf))

theorem adjoints (k : ℕ) (r : ℝ) (hf : commutesStar F) :
    commutesStar (fixed k r F) := by
  obtain ⟨τ,h⟩ := BareAdjoint.exists_adjoint
  exact (respects_star h).mpr
    (moved_fixed reflected (adjoint_ok h) k r ((respects_star h).mp hf))

theorem turn_coordinate (k : ℕ) (i : Fin 4) (h : RightAngle A B)
    (t : Turns A B (M.map Int.cast)) {v w : Bare} (hv : BareTurned A B v w) :
    BareTurned A B (coordinate k i v) (∑ j, (M j i : ℂ) • coordinate k j w) := by
  obtain ⟨g⟩ := from_turn h t
  exact (turn_iff t _ _).mpr (coordinate_axis g (rotate_ok M A B) k i ((turn_iff t _ _).mp hv))

theorem reflect_coordinate (k : ℕ) (i : Fin 4) {v w : Bare} (hv : BareReflected v w) :
    BareReflected (coordinate k i v) (if i = 3 then -coordinate k i w else coordinate k i w) := by
  obtain ⟨τ,h⟩ := BareAdjoint.exists_adjoint
  apply (reflection_iff h _ _).mpr
  have q := moved_coordinate reflected (adjoint_ok h) k i ((reflection_iff h _ _).mp hv)
  by_cases e : i = 3 <;> simpa [reflected, e] using q

end
end TargetBareDifferences

#print axioms TargetBareDifferences.commutesStar
#print axioms TargetBareDifferences.respects_turn
#print axioms TargetBareDifferences.respects_star
#print axioms TargetBareDifferences.turns
#print axioms TargetBareDifferences.adjoints
#print axioms TargetBareDifferences.turn_coordinate
#print axioms TargetBareDifferences.reflect_coordinate
