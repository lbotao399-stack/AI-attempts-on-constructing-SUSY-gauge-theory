import TwistedVacuum.Scale

/-! Summing contributions which differ only above the winding threshold. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E]

def Cover (q : Scale) (s : ℕ) (x y : E) : Prop :=
  ∃ (J : Type) (f g : J → E) (cost : J → ℝ) (C : ℝ),
    HasSum f x ∧ HasSum g y ∧
    (∀ j, cost j < q.c * q.b^s → f j = g j) ∧
    HasSum (fun j => Real.exp (cost j) * ‖f j - g j‖) C ∧ C ≤ q.B

theorem Cover.identical (q : Scale) (s : ℕ) (x : E) : Cover q s x x := by
  refine ⟨Unit,fun _ => x,fun _ => x,fun _ => 0,0,?_,?_,fun _ _ => rfl,?_,q.pos.le⟩
  · simp
  · simp
  · simp

theorem Cover.decay {q : Scale} {s : ℕ} {x y : E} (h : Cover q s x y) :
    dist x y ≤ q.source s := by
  obtain ⟨J,f,g,c,C,hf,hg,he,hs,hC⟩ := h
  rw [dist_eq_norm,Scale.source,neg_mul,mul_comm]
  refine (hf.sub hg).norm_le_of_bounded (hs.mul_left (Real.exp (-(q.c * q.b^s)))) ?_
    |>.trans (mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le)
  intro j
  by_cases hl : c j < q.c * q.b^s
  · simp [he j hl]
  rw [← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (by linarith))

#print axioms TwistedVacuum.Cover
#print axioms TwistedVacuum.Cover.identical
#print axioms TwistedVacuum.Cover.decay

end TwistedVacuum
end
