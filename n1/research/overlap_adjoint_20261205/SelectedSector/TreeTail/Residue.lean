import TreeTail.Faces

/-! Pay the positive residual separately for each plaquette. The subtraction is on the four boundary occurrences before any identifications. -/
namespace XuGap.TreeTail
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalComparison (mask perimeter bonds)
open PatchGap (Plaquette)
open FrameComparison (boundary)
open scoped Classical
variable {m : ℕ} [NeZero m] (S : Finset (Plaquette m)) (B : Finset (Link m))
    (w v : Link m → ℝ) (f : Plaquette m → ℝ)

theorem per_nonneg (h : ∀ b, 0 ≤ w b) (q : Plaquette m) : 0 ≤ perimeter w q :=
  add_nonneg (add_nonneg (h _) (h _)) (add_nonneg (h _) (h _))

theorem per_sub (q : Plaquette m) :
    perimeter (fun b => v b - w b) q = perimeter v q - perimeter w q := by
  unfold perimeter boundary
  ring

theorem pay (h : ∀ b, 0 ≤ w b) :
    ∑ q ∈ S, perimeter w q ≤ 6 * ∑ b ∈ bonds S, w b := by
  have e := PhysicalComparison.counted (mask (bonds S) w)
  have a : ∑ b, mask (bonds S) w b = ∑ b ∈ bonds S, w b := by simp [mask]
  rw [a] at e
  have t (i) : 0 ≤ mask (bonds S) w i := by unfold mask; split; exact h _; exact le_rfl
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_univ_sum_of_nonneg
    (s:=S) (fun q => per_nonneg _ t q)).trans_eq e)
  exact Finset.sum_congr rfl fun q hq => (PhysicalComparison.same S w hq).symm

theorem residual (h : ∀ b, w b ≤ v b)
    (k : ∀ q ∈ S, f q ≤ 4 * perimeter v q) :
    ∑ q ∈ S, max 0 (f q - 4 * perimeter w q) ≤ 24 * ∑ b ∈ bonds S, (v b - w b) := by
  have t (i) : 0 ≤ v i - w i := sub_nonneg.mpr (h i)
  have a := mul_le_mul_of_nonneg_left (pay S _ t) (by norm_num : (0:ℝ) ≤ 4)
  rw [← mul_assoc,show (4:ℝ)*6=24 by norm_num,Finset.mul_sum] at a
  refine le_trans (Finset.sum_le_sum fun q hq => max_le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (per_nonneg _ t q)) ?_) a
  rw [per_sub,mul_sub]
  exact sub_le_sub (k q hq) le_rfl

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.per_nonneg
#print axioms XuGap.TreeTail.per_sub
#print axioms XuGap.TreeTail.pay
#print axioms XuGap.TreeTail.residual
