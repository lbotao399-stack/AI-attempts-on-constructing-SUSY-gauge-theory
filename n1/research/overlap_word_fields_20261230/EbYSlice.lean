import EbYLow
import EbYPower
import EbRange

/-! Locate each approximant, previous approximant and difference inside the
same positive-time range, with explicit bounds before the shift. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus} {A : I → I → ℂ} {D : ℝ} {N : ℕ}

def RangeBound (C : ℝ≥0 → I → I) (E : I → T.U.smooth) (n : ℕ) (x : I →₀ ℂ) (L : ℝ) : Prop :=
  ∃ u, x = shift C (step n) u ∧ size E u ≤ L

def weight (E : I → T.U.smooth) (m : ℕ) (x : I →₀ ℂ) : ℝ :=
  2^m * ‖(T.U.energy m (WordEstimate.read E x) : T.H)‖

theorem use_bound (d : 0 ≤ D) (a : Sharp C E A D N) {n : ℕ} {x y : I →₀ ℂ} {X Y : ℝ}
    (u : RangeBound C E n x X) (v : RangeBound C E n y Y) :
    ‖form A y x‖ ≤ D * (scale n ^ N)⁻¹ * X * Y := by
  obtain ⟨p,rfl,hp⟩ := u
  obtain ⟨q,rfl,hq⟩ := v
  have k := scale_pos n
  have j : 0 ≤ X := (norm_nonneg _).trans hp
  exact (a n p q).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
    hq (norm_nonneg _) (by positivity))

theorem current (s : T.U.SpectrumIn forwardCone) (g : ShiftedWords B C E) (n m : ℕ)
    (x : I →₀ ℂ) : RangeBound C E n (low (shift C (step n)) m x) (weight E m x) := by
  rw [low_factor,Module.End.mul_apply]
  exact ⟨_,rfl,(minus_size g (step_pos n) m x).trans
    (mul_le_mul_of_nonneg_left (increasing s m _) (by positivity))⟩

theorem previous (s : T.U.SpectrumIn forwardCone) (g : ShiftedWords B C E) (r : Retreat C)
    (n m : ℕ) (x : I →₀ ℂ) :
    RangeBound C E (n+1) (low (shift C (step n)) m x) (weight E m x) := by
  obtain ⟨u,e,k⟩ := current s g n m x
  rw [e,smaller r,Module.End.mul_apply]
  exact ⟨_,rfl,(contract g (step_pos _) u).trans k⟩

theorem difference (g : ShiftedWords B C E) (r : Retreat C) (n m : ℕ) (x : I →₀ ℂ) :
    RangeBound C E (n+1) (low (shift C (step (n+1))) m x - low (shift C (step n)) m x)
      (scale (n+1)^m * weight E m x) := by
  rw [← LinearMap.sub_apply,smaller r n,low_delta,Module.End.mul_apply,Module.End.mul_apply]
  refine ⟨_,rfl,(plus_size g (step_pos _) m _).trans ?_⟩
  unfold weight
  rw [mul_left_comm (scale (n+1)^m)]
  refine mul_le_mul_of_nonneg_left ((power B C E g _ (step_pos _) m x).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (step_le _) m) (norm_nonneg _)

#print axioms SlabTransfer.RangeBound
#print axioms SlabTransfer.weight
#print axioms SlabTransfer.use_bound
#print axioms SlabTransfer.current
#print axioms SlabTransfer.previous
#print axioms SlabTransfer.difference
end SlabTransfer
