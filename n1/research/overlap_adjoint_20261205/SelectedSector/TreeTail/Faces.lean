import TreeTail.Peak

/-! Positive parts of the plaquette errors. Square only after subtracting the actual lifted input term. -/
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

def loss (q : Plaquette m) :=
  max 0 (TreeSlice.curvature V q - term R hl U D P q) ^ 2

theorem loss_cont (q : Plaquette m) :
    Continuous (fun x : X => loss R P x.1 x.2 hl D q) := by
  exact (continuous_const.max (((face q).comp continuous_snd).sub
    (continuous_const.mul ((box R P _).comp continuous_fst)))).pow 2

theorem losses (Q : Config m)
    (h : ∀ q ∈ S, TreeSlice.curvature V q ≤ perimeter (TreeSlice.noise V Q) q +
      term R hl U D P q) :
    ∑ q ∈ S, loss R P U V hl D q ≤ 24 * fluctuation V Q (bonds S) := by
  refine le_trans ?_ (PhysicalComparison.localized S (TreeSlice.noise V Q))
  refine Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (le_max_left _ _)
    (max_le ?_ (sub_le_iff_le_add.mpr (h q hq))) 2
  exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.loss
#print axioms XuGap.TreeTail.loss_cont
#print axioms XuGap.TreeTail.losses
