import EbYBlock
import EbYRate

/-! The approximant and its increment both factor through positive time.
The increment also has a full extra factor (1 − U)^m. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
namespace SlabTransfer
variable {I : Type} {C : ℝ≥0 → I → I}

theorem low_factor (A : Module.End ℂ (I →₀ ℂ)) (m : ℕ) :
    low A m = A * block (1-A) m := by
  have h := mul_neg_geom_sum (1-A) m
  rw [show 1 - (1 - A) = A from by abel] at h
  exact h.symm

theorem delta_ring {R : Type} [Ring R] (A : R) (m : ℕ) :
    (1 - (1 - A)^m) - (1 - (1 - A*A)^m) =
      A * (∑ i ∈ Finset.range m, (1+A)^i) * (1-A)^m := by
  have h := mul_geom_sum (1+A) m
  rw [add_sub_cancel_left] at h
  have k : Commute (1+A) (1-A) := by
    show (1+A) * (1-A) = (1-A) * (1+A)
    noncomm_ring
  rw [h,show 1 - A * A = (1+A)*(1-A) from by noncomm_ring,k.mul_pow]
  noncomm_ring

theorem low_delta (A : Module.End ℂ (I →₀ ℂ)) (m : ℕ) :
    low A m - low (A * A) m = A * block (1+A) m * (1-A)^m :=
  delta_ring A m

theorem low_shift (r : Retreat C) (t s : ℝ≥0) (m : ℕ) (x : I →₀ ℂ) :
    low (shift C t) m (shift C s x) = shift C s (low (shift C t) m x) := by
  have h : Commute (shift C t) (shift C s) := by
    show shift C t * shift C s = shift C s * shift C t
    rw [shift_add r,shift_add r,add_comm]
  have c : ∀ {R : Type} [Ring R] {A B : R}, Commute A B → Commute (1-(1-A)^m) B :=
    fun {_ _ _ _} v => (Commute.one_left _).sub_left (((Commute.one_left _).sub_left v).pow_left m)
  have k : Commute (low (shift C t) m) (shift C s) :=
    c (R := Module.End ℂ (I →₀ ℂ)) (A := shift C t) (B := shift C s) h
  exact DFunLike.congr_fun k.eq x

theorem smaller (r : Retreat C) (n : ℕ) :
    shift C (step n) = shift C (step (n+1)) * shift C (step (n+1)) := by
  rw [shift_add r,step_double]

#print axioms SlabTransfer.low_factor
#print axioms SlabTransfer.delta_ring
#print axioms SlabTransfer.low_delta
#print axioms SlabTransfer.low_shift
#print axioms SlabTransfer.smaller
end SlabTransfer
