import TreeTail.Continuous

/-! Subtract the lifted plaquette term with a positive part before squaring. Include a zero for every link outside the indicated crossing. -/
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

def excess (e : Link (l*m)) :=
  max 0 (chord (TreePaths.reduced τ U e * (copied l (center l) V e)⁻¹) -
    C * AxialSupply.curvature R (source l m e.1) U P)

def hit (b : Link m) (e : Link (l*m)) :=
  if crosses l m (center l) e.1 e.2 ∧ bond l m e = b
  then excess τ R P C U V e ^ 2 else 0

theorem edge_cont (e : Link (l*m)) :
    Continuous (fun x : X => excess τ R P C x.1 x.2 e) := by
  have h := (continuous_apply e).comp (TreeSlice.copied_continuous l m)
  exact continuous_const.max ((chordContinuous.comp
    (((reduce τ e).comp continuous_fst).mul (h.comp continuous_snd).inv)).sub
    (continuous_const.mul ((box R P (source l m e.1)).comp continuous_fst)))

theorem hit_cont (b : Link m) (e : Link (l*m)) :
    Continuous (fun x : X => hit τ R P C x.1 x.2 b e) := by
  unfold hit
  split
  · exact (edge_cont τ R P C e).pow 2
  · exact continuous_const

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.excess
#print axioms XuGap.TreeTail.hit
#print axioms XuGap.TreeTail.edge_cont
#print axioms XuGap.TreeTail.hit_cont
