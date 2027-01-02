import LocalRatios.Width

/-! The local comparison uses the original tagged sampling policies. Their effect on the retained rows is removed by the proved germ identity. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse parent_distance)
open AxialCopies (Geometry Admitted Terms Bonds Squares copied)
open PatchGap (Label Bond potential rows)
open PhysicalWindows (cell Coordinate activeSet liveLinks keep held)
open ActualSelectedGramWindowBinding851 Sprint19
open Step17Source.Occupied.Marked
open SourceWeights (Kernels)
open scoped Matrix.Norms.Operator
variable {l m r : ℕ} [NeZero l] [NeZero m]
  {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
  {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
  {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
  {F C R B M cut : ℕ} {t δ σ r₀ k d₀ v : ℝ} {h : H} {s : Finset (Bond S T I)}
  {G : Kernels H l m}
variable [Fintype H] {ι ι' : Type}

structure Slice (a : Geometry H l m S T J K I) (G : Kernels H l m)
    (cut : ℕ) (δ σ r₀ : ℝ) (ι : Type) where
  V : Config m
  A : Config (l*m)
  seeds : Finset (ActualNativeFaceSelectorBall851.Site m)
  tree : Finset (Link (l*m))
  policy : H → Link m → Config (l*m) → SU2
  W : Sprint19.Windows ι (Coordinate (l*m))
  mask : W.active = activeSet (liveLinks l m (AxialCopies.center l) seeds tree r₀)

variable (x : Slice a G cut δ σ r₀ ι)

def Slice.offset (z : Coordinate (l*m)) :=
  HeldChart.logarithm (fundamental (x.A z.1 * (copied l (AxialCopies.center l) x.V z.1)⁻¹)) z.2

def Slice.table : Table ι (AxialCopies.center l) r₀ (potential a.read) where
  raw := rows (AxialCopies.entries a (G.actual cut δ σ x.V) x.V)
  seeds := x.seeds
  tree := x.tree
  offset := x.offset
  W := x.W
  mask := x.mask
  stencil := AxialCopies.possible _ _ _

def Slice.literal := OrderedLinks.literal a G cut δ σ x.V x.A x.seeds x.tree r₀ x.policy x.V

structure Admits (x : Slice a G cut δ σ r₀ ι) (h : H) (F C R B : ℕ)
    (s : Finset (Bond S T I)) (t k d₀ v : ℝ) : Prop where
  selected : Admitted a (G.actual cut δ σ x.V) x.V x.seeds h F C R B s t δ r₀ k
  small : t ≤ TreeSlice.band F C s (16*B*k) d₀ v
  sample : ∀ i b U, TreeSlice.obeys (a.bond i b) U d₀ v (x.policy i b U)

theorem untag (u : Admits x h F C R B s t k d₀ v) (bs : Bonds a F C R s) :
    x.literal = keep x.table.live (potential a.read) x.table.rows := by
  exact (TreeSlice.roster (tree:=x.tree) u.selected bs u.small x.policy u.sample).self_of_nhds
    (G.actual cut δ σ x.V) (PhysicalWindows.frozen l m (AxialCopies.center l) x.seeds x.tree r₀)
    x.offset

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.Slice
#print axioms XuGap.LocalRatios.Slice.offset
#print axioms XuGap.LocalRatios.Slice.table
#print axioms XuGap.LocalRatios.Slice.literal
#print axioms XuGap.LocalRatios.Admits
#print axioms XuGap.LocalRatios.untag
