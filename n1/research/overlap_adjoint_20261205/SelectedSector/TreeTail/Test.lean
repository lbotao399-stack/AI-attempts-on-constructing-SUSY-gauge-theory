import TreeTail.Union

/-! The continuous statistic on the pair of input and output fields does not depend on an unobserved predictor tag. -/
namespace XuGap.TreeTail
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851
open AxialCopies (source center crosses copied bond)
open PhysicalComparison (energy bonds fluctuation perimeter term)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
variable (τ : Site m → Equiv.Perm (Fin 4))
    (R P : ℕ) (C : ℝ) (U : Config (l*m)) (V : Config m)
    (B : Finset (Link m)) (S : Finset (Plaquette m))
local notation "X" => Config (l*m) × Config m
variable (hl : 0 < l) (D : ℝ)

def total := charge S B (peak τ R P C U V) (loss R P U V hl D)

theorem per_cont (q : Plaquette m) :
    Continuous (fun x : X => perimeter (peak τ R P C x.1 x.2) q) :=
  ((peak_cont τ R P C _).add (peak_cont τ R P C _)).add
    ((peak_cont τ R P C _).add (peak_cont τ R P C _))

theorem joint_cont :
    Continuous (fun x : X => total τ R P C x.1 x.2 B S hl D) :=
  (continuous_finsetSum _ fun b _ => peak_cont τ R P C b).add
    ((continuous_finsetSum _ fun q _ => continuous_const.max
      ((loss_cont R P hl D q).sub (continuous_const.mul (per_cont τ R P C q)))).div_const _)

theorem peak_nn (b : Link m) : 0 ≤ peak τ R P C U V b := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Link (l*m)))
  refine Finset.le_sup'_of_le _ (Finset.mem_univ e) ?_
  unfold hit
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem both :
    max (∑ b ∈ B ∪ bonds S, peak τ R P C U V b) ((∑ q ∈ S, loss R P U V hl D q)/24) ≤
      total τ R P C U V B S hl D :=
  covers S B _ _ (peak_nn τ R P C U V)

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.total
#print axioms XuGap.TreeTail.per_cont
#print axioms XuGap.TreeTail.joint_cont
#print axioms XuGap.TreeTail.peak_nn
#print axioms XuGap.TreeTail.both
