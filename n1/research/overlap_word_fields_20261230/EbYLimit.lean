import EbYDiff
import EbYBack
import EbYLow

/-! Use the fixed retreat of the two finite combinations to take the limit.
The unshifted kernel does not have to be continuous a priori. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus} {A : I → I → ℂ} {D : ℝ} {N : ℕ}

theorem low_size (g : ShiftedWords B C E) (n m : ℕ) (x : I →₀ ℂ) :
    size E (low (shift C (step n)) m x) ≤ 2^m * size E x := by
  rw [low_factor,Module.End.mul_apply]
  exact (contract g (step_pos n) _).trans (minus_size g (step_pos n) m x)

theorem recover (g : ShiftedWords B C E) (r : Retreat C) (d : 0 ≤ D) (a : Sharp C E A D N)
    (x y : I →₀ ℂ) (m : ℕ) :
    Tendsto (fun n => form A (low (shift C (step n)) (m+1) y)
      (low (shift C (step n)) (m+1) x)) atTop (𝓝 (form A y x)) := by
  obtain ⟨k,⟨u,rfl⟩,⟨v,rfl⟩⟩ := ((common r x).and (common r y)).exists
  have H := scale_pos k
  let L := D * (scale k ^ N)⁻¹
  have l : 0 ≤ L := by unfold L; positivity
  have p := ((gap g m u).const_mul L).mul_const (size E v)
  have q := (gap g m v).const_mul (L * (2^(m+1) * size E u))
  have z := p.add q
  simp only [mul_zero,zero_mul,add_zero] at z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z
  rw [low_shift r,low_shift r,norm_sub_rev]
  refine (fixed_diff a k u v _ _).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (low_size g n (m+1) u) l) (norm_nonneg _)

#print axioms SlabTransfer.low_size
#print axioms SlabTransfer.recover
end SlabTransfer
