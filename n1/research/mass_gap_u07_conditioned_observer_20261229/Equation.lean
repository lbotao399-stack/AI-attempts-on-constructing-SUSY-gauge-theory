import PairObserver.Mirror

/-! The occupied graph from the original finite equation and a multiplier on exactly the removed rows. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι α γ : Type} [Fintype ι] [Fintype α] [Fintype γ]
open VacuumRank
variable {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  {m : ℝ}

variable [DecidableEq ι] [DecidableEq α]
  {P D : Matrix ι ι ℂ} {x y : EuclideanSpace ℂ ι}

abbrev vec (ι : Type) := EuclideanSpace ℂ ι

def act {τ : Type} (A : Matrix τ ι ℂ) (v : vec ι) := Matrix.toEuclideanLin A v

omit [Fintype γ] in
theorem compose (A : Matrix γ α ℂ) (B : Matrix α ι ℂ) (v : vec ι) :
    act (A * B) v = act A (act B v) := by
  apply PiLp.ext
  intro i
  change ((A * B) *ᵥ (v : ι → ℂ)) i = (A *ᵥ (B *ᵥ (v : ι → ℂ))) i
  rw [Matrix.mulVec_mulVec]

omit [DecidableEq α] in
theorem acting (A : Matrix α ι ℂ) (v : vec ι) :
    ‖act A v‖ ≤ ‖A‖ * ‖v‖ := Matrix.l2_opNorm_mulVec A v

theorem unit_act (v : vec ι) : act (1 : Matrix ι ι ℂ) v = v := by
  simp [act,Matrix.toEuclideanLin_apply]

omit [DecidableEq α] in
theorem act_diff (B A : Matrix α ι ℂ) (v : vec ι) :
    act (A - B) v = act A v - act B v := by
  simp [act]

omit [Fintype α] [DecidableEq α] in
theorem act_zero (v : vec ι) : act (0 : Matrix α ι ℂ) v = 0 := by simp [act]

omit [DecidableEq α] in
theorem act_add (B : Matrix α ι ℂ) (v w : vec ι) :
    act B (v+w) = act B v + act B w := map_add _ _ _

omit [DecidableEq α] in
theorem act_neg (B : Matrix α ι ℂ) (v : vec ι) : act B (-v) = -act B v := map_neg _ _

theorem act_cancel (h : IsUnit P) (a : act P x = act P y) : x = y := by
  obtain ⟨A,e⟩ := h
  rw [← e] at a
  have d := congrArg (act (↑(A⁻¹) : Matrix ι ι ℂ)) a
  rwa [← compose, ← compose, Units.inv_mul, unit_act, unit_act] at d

/-- P is the massive fine matrix. On the unit space the equation forces x to vanish. -/
def constrained (D P : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (x y : vec ι) :=
  act U x = 0 ∧ ∃ z : vec α, act P x = act (1-D) (y + act Uᴴ z)

theorem eliminate (h : J * gram K U = 1) (r : gram K U * J = 1)
    (pk : P * K = 1 - D) (hp : IsUnit P) :
    constrained D P U x y ↔ act (conditioned K U J) y = x := by
  constructor
  · rintro ⟨u,z,b⟩
    have c : act K (y + act Uᴴ z) = x := by
      apply act_cancel hp
      rw [← compose,pk,b]
    have l : act (deflate K U J) x = x := by
      rw [deflate,act_diff,unit_act,compose,u]
      simp [act]
    have e : act (conditioned K U J) (y + act Uᴴ z) = x := by
      rw [conditioned,compose,c,l]
    rwa [act_add,← compose,conditional_right _ _ _ h,act_zero,add_zero] at e
  intro j
  rw [← j]
  constructor
  · rw [← compose,conditional_left _ _ _ r,act_zero]
  refine ⟨-act (response K U J) y,?_⟩
  rw [occupied,← compose,← Matrix.mul_assoc,pk,compose,
    act_diff (Uᴴ * response K U J),unit_act,
    compose,act_neg,sub_eq_add_neg y]

#print axioms PairObserver.vec
#print axioms PairObserver.act
#print axioms PairObserver.compose
#print axioms PairObserver.acting
#print axioms PairObserver.unit_act
#print axioms PairObserver.act_diff
#print axioms PairObserver.act_zero
#print axioms PairObserver.act_add
#print axioms PairObserver.act_neg
#print axioms PairObserver.act_cancel
#print axioms PairObserver.constrained
#print axioms PairObserver.eliminate

end PairObserver
end
