import JointBox.Offset

/-! Both the dressed link sum of a restricted frame and the actual plaquette sum are dominated by their sums on the containing box. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open AxialSupply (Box lift site room up rise stay)
open PatchPaths (edge links edge_nonneg links_nonneg)
open AxialCopies (distance relative left_iso right_iso)
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {p q : ℕ}
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
variable {o : Offset} (ho : fits q o) (g : Box (p+q) → SU2)

open AxialSupply (price price_nonneg curvature sorted sorted_faces)

theorem restrict_edge (x : Box p) (i : Fin 4) :
    edge R (center b o) U (g ∘ insertAt ho) x i ≤ edge R b U g (insertAt ho x) i := by
  by_cases hx : room x i
  · rw [edge,edge,if_pos hx,if_pos (space ho hx),centers]
    simp only [Function.comp_apply,neighbor ho hx,le_refl]
  rw [edge,if_neg hx]
  exact edge_nonneg _ _ _ _ _ _

theorem restrict_links :
    links R (center b o) U (g ∘ insertAt ho) ≤ links R b U g := by
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
    restrict_edge R b U ho g x i).trans ?_
  exact inject _ (distinct ho) (fun z => ∑ i, edge R b U g z i)
    (fun _ => Finset.sum_nonneg (fun _ _ => edge_nonneg _ _ _ _ _ _))

theorem restrict_price (x : Box p) (i j : Fin 4) :
    price R (center b o) U x i j ≤ price R b U (insertAt ho x) i j := by
  by_cases hx : room x i ∧ room x j
  · rw [price,price,if_pos hx,if_pos (And.intro (space ho hx.1) (space ho hx.2)),centers]
  rw [price,if_neg hx]
  exact price_nonneg _ _ _ _ _ _

include ho in
theorem restrict_faces (p : ℕ) :
    curvature R (center b o) U p ≤ curvature R b U (p+q) := by
  rw [← sorted_faces,← sorted_faces]
  unfold sorted
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h]
    refine (Finset.sum_le_sum fun x _ => restrict_price R b U ho x i j).trans ?_
    exact inject _ (distinct ho) (fun z => price R b U z i j)
      (fun _ => price_nonneg _ _ _ _ _ _)
  simp [h]

end
end XuGap.JointBox
#print axioms XuGap.JointBox.restrict_edge
#print axioms XuGap.JointBox.restrict_links
#print axioms XuGap.JointBox.restrict_price
#print axioms XuGap.JointBox.restrict_faces
