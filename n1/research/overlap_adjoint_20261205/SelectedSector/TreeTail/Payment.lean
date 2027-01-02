import TreeTail.Test

/-! Compare the joint observable to the sum of squared noises on the union. The same predictor must serve both tests. -/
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

theorem payment (Q : Config m)
    (link : ∀ e : Link (l*m), chord (TreePaths.reduced τ U e * (copied l (center l) V e)⁻¹) ≤
      C * AxialSupply.curvature R (source l m e.1) U P + TreeSlice.noiseAt V Q e)
    (plaquette : ∀ q ∈ S, TreeSlice.curvature V q ≤ perimeter (TreeSlice.noise V Q) q +
      term R hl U D P q) :
    total τ R P C U V B S hl D ≤ fluctuation V Q (B ∪ bonds S) := by
  refine all S B _ (fun b => TreeSlice.noise V Q b ^ 2) _ (limit τ R P C U V Q link) ?_
  intro q hq
  refine le_trans ?_ (PhysicalComparison.around_sq (TreeSlice.noise V Q) q)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (per_nonneg _ (fun _ => Real.sqrt_nonneg _) q)
    (sub_le_iff_le_add.mpr (plaquette q hq))) 2

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.payment
