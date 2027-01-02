import TreeTail.Edge

/-! The maximum over all crossings of one stored coarse bond keeps its single noise key, even at small periods. -/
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

def peak (b : Link m) :=
  Finset.univ.sup' Finset.univ_nonempty (hit τ R P C U V b)

theorem peak_cont (b : Link m) :
    Continuous (fun x : X => peak τ R P C x.1 x.2 b) :=
  Continuous.finset_sup'_apply (f:=fun e (x : X) => hit τ R P C x.1 x.2 b e)
    Finset.univ_nonempty (fun e _ => hit_cont τ R P C b e)

theorem occurrence (e : Link (l*m)) (hc : crosses l m (center l) e.1 e.2) :
    excess τ R P C U V e ^ 2 ≤ peak τ R P C U V (bond l m e) := by
  refine Finset.le_sup'_of_le _ (Finset.mem_univ e) ?_
  rw [hit,if_pos ⟨hc,rfl⟩]

theorem limit (Q : Config m)
    (h : ∀ e : Link (l*m), chord (TreePaths.reduced τ U e * (copied l (center l) V e)⁻¹) ≤
      C * AxialSupply.curvature R (source l m e.1) U P + TreeSlice.noiseAt V Q e)
    (b : Link m) :
    peak τ R P C U V b ≤ TreeSlice.noise V Q b ^ 2 := by
  unfold peak
  rw [Finset.sup'_le_iff]
  intro e _
  unfold hit
  split
  · next a =>
    have k := h e
    rw [TreeSlice.noiseAt,if_pos a.1,a.2,add_comm] at k
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le (Real.sqrt_nonneg _)
      (sub_le_iff_le_add.mpr k)) 2
  · exact sq_nonneg _

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.peak
#print axioms XuGap.TreeTail.peak_cont
#print axioms XuGap.TreeTail.occurrence
#print axioms XuGap.TreeTail.limit
