import AxialCopies.Reach
import AxialCopies.Admit

/-! Locate all arguments of any selected noise parent from one active witness. The witness can occur solely among extra potential arguments. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : Fin 3}

variable {k : ℝ} {s : Finset (Bond S T I)}
    (q : Admitted a d V seeds h F C R B s t δ r k)

variable {h' : H} {b : Link m}

structure Bonds (a : Geometry H l m S T J K I) (F C R : ℕ)
    (s : Finset (Bond S T I)) : Prop where
  lengths : ∀ j b, (a.bond j b).Length F C
  templates : ∀ j b, (a.bond j b).b ∈ s
  extra : ∀ j b e, e ∈ a.extra j b →
    nativeSupDist (anchor (a.bond j b).start) (anchor e.1) ≤ 4*R
  start : ∀ j b, (a.bond j b).start = root l b.1
  finish : ∀ j b, (a.bond j b).finish = root l (advance b.1 b.2)

variable (v : Bonds a F C R s)

include q v in
theorem read_bound (he : e ∈ a.read.bond h' b) :
    nativeSupDist (anchor (a.bond h' b).start) (anchor e.1) ≤ 4*R := by
  rcases Finset.mem_union.mp he with t|t
  · exact (all_reads (v.lengths _ _) t).trans (by have := q.size; omega)
  exact v.extra _ _ _ t

include q v in
theorem bond_radius (he : e ∈ a.read.bond h' b) {f : Link (l*m)}
    (hf : f ∈ (a.bond h' b).links) :
    nativeSupDist (anchor e.1) (anchor f.1) ≤ 8*(2*R)+1 :=
  ((distance_add _ _ _).trans (Nat.add_le_add
    ((distance_reverse _ _).trans (read_bound q v he))
    (all_reads (v.lengths _ _) hf))).trans (by have := q.size; omega)

include q v in
theorem bond_weak (he : e ∈ a.read.bond h' b)
    (live : e ∈ liveLinks l m (center l) seeds tree r) :
    (a.bond h' b).WeakPatch (copied l (center l) V)
      (frame l (center l) V e.1 B) F C (16*B*δ) := by
  have hk := nonneg_of_mul_nonneg_left (q.nn.trans q.bound) q.pos
  refine ⟨v.lengths _ _,?_,width q.nn _,q.controls.small,
    chart hk q.pos q.small q.bound q.nn (v.templates _ _)⟩
  intro f hf
  exact local_test q.flags q.nn live q.margin q.period q.range 0 (f,0)
    (bond_radius q v he hf)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.Bonds
#print axioms XuGap.AxialCopies.read_bound
#print axioms XuGap.AxialCopies.bond_radius
#print axioms XuGap.AxialCopies.bond_weak
