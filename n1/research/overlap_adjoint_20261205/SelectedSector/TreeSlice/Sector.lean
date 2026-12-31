import TreeSlice.Reach

/-! Collect only the primitive hypotheses for one physical sector. The coverage may include additional seeds. Both profile values and differentiated sectors enter by the same support statement. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (Paths source center cell cell_advance crosses bond copied axial lowerCorner face)
variable {l m : ℕ} [NeZero l] [NeZero m] {R : ℕ}
    {tree : Finset (Link (l*m))} {e : Link (l*m)} (a : Paths l m tree)
    {A : Config (l*m)} {V : Config m}

open FrozenLog (Profile)
open PatchGap (Plaquette)
open AxialCopies (incident bad)
variable (χ : Profile) {Q : Config m} {t D W r : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}

open OccupiedCover (distance_add distance_reverse distance_self)
open PhysicalWindows (liveLinks parents)
variable {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {B M : ℕ} {f : Link (l*m)}

open AxialCopies (Bonds Geometry Squares)
open PatchGap (Bond Label potential)
variable {S T J K I H : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {F C : ℕ} {s : Finset (Bond S T I)} {h : H} {j : Geometry H l m S T J K I}

    {d v c : ℝ}

structure Sector (j : Geometry H l m S T J K I) (h : H) (s : Finset (Bond S T I))
    (A : Config (l*m)) (V Q : Config m) (tree : Finset (Link (l*m)))
    (seeds : Finset (ActualNativeFaceSelectorBall851.Site m))
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m))
    (F C R B M : ℕ) (t δ D W d v r : ℝ) : Prop where
  odd : l = 2*(l/2)+1
  bonds : Bonds j F C R s
  squares : Squares j M
  size : 8*l+1 + 2*F + C ≤ R
  period : 2*R+1 < l*m
  box : l/2 + 9*R ≤ B*l
  margin : (↑(span B M+B):ℝ) ≤ 10*r
  one : ∀ e ∈ tree, A e = 1
  pair : 0 < d
  connector : 0 < v
  choice : ∀ b, obeys (j.bond h b) A d v (Q b)
  sub : locations l V δ fine block ⊆ seeds
  support : Supported D W t A V Q fine block
  pos : 0 < t
  noise : 0 < W
  tight : 2*D ≤ 1

def coefficient (l R F C : ℕ) (s : Finset (Bond S T I)) (d v W : ℝ) :=
  price l R F C s d v + 2*W

omit [NeZero l] in
theorem coefficient_nn (hw : 0 ≤ W) :
    0 ≤ coefficient l R F C s d v W := add_nonneg price_nn (by positivity)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.Sector
#print axioms XuGap.TreeSlice.coefficient
#print axioms XuGap.TreeSlice.coefficient_nn
