import PrimitiveRatios.Prediction

/-! Locate the plaquette arguments at their actual traversal corner and the prediction inputs at the oriented bond site. -/
namespace XuGap.PrimitiveRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open PatchGap (Plaquette oriented coord)
open AxialCopies (cell copied)
open PhysicalWindows (Coordinate)
open SourceWeights (Lift Row Output Proper Source block acts)
open scoped Matrix.Norms.Operator
variable {l m n cut r : ℕ} [NeZero l] [NeZero m] [NeZero n]
    {U V : Config n} {x y : Site n} {a b ρ Z δ σ : ℝ}
open SourceWeights (Kernels Costs faceSite bondSite inspect)
open AxialCopies (Geometry Terms Bonds Squares Admitted entries)
open PatchGap (Bond potential rows)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
variable {H : Type} {a₀ : Geometry H l m S T J K I} {G : Kernels H l m}
  {i : H} {M B F C R : ℕ} {e : Link (l*m)} {p : Plaquette (l*m)} {d : Link m}
  {X Y : Config m} {k r₀ t : ℝ} {h : H} {s : Finset (Bond S T I)}
  {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
  (sq : Squares a₀ M) (g : Costs a₀ G cut ρ Z)
  (ad : Admitted a₀ (G.actual cut δ σ X) X seeds h F C R B s t δ r₀ k)
  (bs : Bonds a₀ F C R s) (hδ : 0 < δ) (hσ : 0 < σ)

include sq in
theorem square_links (w : Within X Y (faceSite a₀ i p) 2)
    (e : Link (l*m)) (he : e ∈ a₀.read.square i p) :
    copied l (AxialCopies.center l) X e = copied l (AxialCopies.center l) Y e := by
  have t := (OccupiedCover.distance_add _ _ _).trans
    (Nat.add_le_add (SourceWeights.face_shift sq i p) (AxialCopies.square_range sq he))
  have u := w (cell l m (AxialCopies.center l) e.1,e.2)
    (show SourceWeights.dist _ (cell l m (AxialCopies.center l) e.1) ≤ 2 by
      unfold SourceWeights.dist; exact_mod_cast t)
  simp only [copied,u]

include ad bs in
theorem noise_links (w : Within X Y (bondSite a₀ i d) (B+1))
    (e : Link (l*m)) (he : e ∈ (a₀.bond i d).links) :
    copied l (AxialCopies.center l) X e = copied l (AxialCopies.center l) Y e := by
  have v := SourceWeights.bond_reach (i:=i) (e:=d) (u:=e) ad bs (Finset.mem_union_left _ he)
  have u := w (cell l m (AxialCopies.center l) e.1,e.2) v
  simp only [copied,u]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.square_links
#print axioms XuGap.PrimitiveRatios.noise_links
