import LocalBounds.OrbitStrings
/-! Ladder constants and the last nonzero lowering level.
These statements include the zero highest vector. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable (poly : tensorOrbits A) {n k : ℕ}

theorem Compose.upper_weight (h : rightH poly x = (n:ℂ) • x) (j : ℕ) :
    rightH poly ((rightE poly ^ j) x) = ((n+2*j:ℕ):ℂ) • (rightE poly ^ j) x := by
  rw [string_weight (bracket_he poly) h]
  push_cast
  ring_nf

theorem Compose.lower_weight (h : rightH poly x = (n:ℂ) • x) (j : ℕ) :
    rightH poly ((rightF poly ^ j) x) =
      ((n:ℂ)-2*(j:ℂ)) • (rightF poly ^ j) x := by
  rw [string_weight (bracket_hf poly) h]
  ring_nf

theorem Compose.ladder_step (h : rightH poly x = (n:ℂ) • x)
    (top : rightE poly x = 0) (j : ℕ) :
    rightE poly ((rightF poly ^ (j+1)) x) =
      (((j:ℂ)+1)*((n:ℂ)-j)) • (rightF poly ^ j) x := by
  induction j with
  | zero => simp [bracket_ef poly,h,top]
  | succ j ih =>
    rw [pow_succ' _ (j+1),Module.End.mul_apply,bracket_ef,lower_weight poly h,ih,
      map_smul,← Module.End.mul_apply,← pow_succ',Nat.cast_succ]
    module

theorem Compose.ladder_last (h : rightH poly x = (n:ℂ) • x)
    (top : rightE poly x = 0) : (rightF poly ^ (n+1)) x = 0 := by
  obtain ⟨j,last⟩ := lowering_ends poly h
  have end' : (rightF poly ^ (n+1+j)) x = 0 := by
    rw [pow_add,Module.End.mul_apply,last,map_zero]
  clear last
  induction j with
  | zero => exact end'
  | succ j ih =>
    have coeff : (((n+1+j:ℕ):ℂ)+1)*((n:ℂ)-((n+1+j:ℕ):ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast Nat.succ_ne_zero (n+1+j)
      · apply sub_ne_zero.mpr
        exact_mod_cast (show n ≠ n+1+j by omega)
    have step := ladder_step poly h top (n+1+j)
    rw [Nat.add_assoc (n+1) j 1,end',map_zero] at step
    exact ih ((smul_eq_zero.mp step.symm).resolve_left coeff)

theorem Compose.ladder_return (h : rightH poly x = (n:ℂ) • x)
    (top : rightE poly x = 0) (hk : k ≤ n) :
    ∃ c : ℂ, (rightE poly ^ k) (c • (rightF poly ^ k) x) = x := by
  induction k with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    have nz : (((j:ℂ)+1)*((n:ℂ)-j)) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast Nat.succ_ne_zero j
      · apply sub_ne_zero.mpr
        exact_mod_cast (show n ≠ j by omega)
    refine ⟨c / (((j:ℂ)+1)*((n:ℂ)-j)),?_⟩
    rw [pow_succ (rightE poly),Module.End.mul_apply,map_smul,ladder_step poly h top,
      smul_smul,div_mul_cancel₀ _ nz,hc]

theorem Compose.ladder_peel (h : rightH poly x = (n:ℂ) • x)
    (top : (rightE poly ^ (k+1)) x = 0) :
    let y := (rightE poly ^ k) x
    rightH poly y = ((n+2*k:ℕ):ℂ) • y ∧ rightE poly y = 0 ∧
    ∃ c : ℂ, rightH poly (c • (rightF poly ^ k) y) =
        (n:ℂ) • (c • (rightF poly ^ k) y) ∧
      (rightE poly ^ k) (x - c • (rightF poly ^ k) y) = 0 := by
  have high := upper_weight poly h k
  rw [pow_succ',Module.End.mul_apply] at top
  obtain ⟨c,hc⟩ := ladder_return poly high top (show k ≤ n+2*k by omega)
  refine ⟨high,top,c,?_,?_⟩
  · rw [map_smul,lower_weight poly high]
    push_cast
    module
  · rw [map_sub,hc,sub_self]

#print axioms XuGap.Compose.upper_weight
#print axioms XuGap.Compose.lower_weight
#print axioms XuGap.Compose.ladder_step
#print axioms XuGap.Compose.ladder_last
#print axioms XuGap.Compose.ladder_return
#print axioms XuGap.Compose.ladder_peel
end XuGap
