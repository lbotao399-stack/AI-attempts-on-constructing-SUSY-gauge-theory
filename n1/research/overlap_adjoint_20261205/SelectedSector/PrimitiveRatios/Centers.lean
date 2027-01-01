import PrimitiveRatios.Copies

/-! An incident coordinate reaches the correct row origin within one radius. Four more radii suffice for all nested source tests. -/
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

omit [Fintype S] [Fintype T] in
include sq in
theorem targets {p' : Plaquette (l*m)} (h : p' ∈ a₀.target i p) :
    SourceWeights.dist (faceSite a₀ i p) (faceSite a₀ i p') ≤ (M:ℝ)+2 := by
  have t := (OccupiedCover.distance_add _ _ _).trans
    (Nat.add_le_add (SourceWeights.face_shift sq i p) (sq.reach i p p' h))
  have u := (OccupiedCover.distance_add _ _ _).trans
    (Nat.add_le_add t ((OccupiedCover.distance_reverse _ _).trans (SourceWeights.face_shift sq i p')))
  unfold SourceWeights.dist
  exact_mod_cast u.trans (by omega : 1+M+1 ≤ M+2)

theorem ceiling (hr : 5 ≤ r) (hc : cut ≤ r) (hi : inspect δ σ ≤ r) :
    2*(cut:ℝ)+inspect δ σ+4 ≤ 4*(r:ℝ)-1 := by
  linarith only [hi,Nat.cast_le (α:=ℝ) |>.mpr hc,show (5:ℝ) ≤ r by exact_mod_cast hr]

variable (hr : 5 ≤ r) (hc : cut ≤ r) (hi : inspect δ σ ≤ r) (hm : 2*(M+1)+B ≤ r)

include sq hm in
theorem at_face (he : e ∈ PatchGap.fineReads a₀.read i p)
    (u : Within X Y (cell l m (AxialCopies.center l) e.1) (5*r-1)) :
    Within X Y (faceSite a₀ i p) (4*r-1) := by
  apply move u
  rw [SourceWeights.dist_swap]
  linarith only [SourceWeights.fine_reach sq he,show (M:ℝ)+2 ≤ r by exact_mod_cast
    (by omega : M+2 ≤ r)]

include ad bs hm in
theorem at_bond (he : e ∈ a₀.read.bond i d)
    (u : Within X Y (cell l m (AxialCopies.center l) e.1) (5*r-1)) :
    Within X Y (bondSite a₀ i d) (4*r-1) := by
  apply move u
  rw [SourceWeights.dist_swap]
  linarith only [SourceWeights.bond_reach ad bs he,show (B:ℝ)+1 ≤ r by exact_mod_cast
    (by omega : B+1 ≤ r)]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.targets
#print axioms XuGap.PrimitiveRatios.ceiling
#print axioms XuGap.PrimitiveRatios.at_face
#print axioms XuGap.PrimitiveRatios.at_bond
