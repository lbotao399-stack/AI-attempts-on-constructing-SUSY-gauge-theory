import TwistPatch

/-!
# The connected stationary term on the flat neighbourhood
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental colorBasis)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n : ℕ} [NeZero n]
open XuGap.ActualNativeStationaryRows
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeTorusWeight (torusNatDist torusShift torusNatDist_le indexNatLength torusWeight)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate nativeRate_nonneg)
variable {s : Selection} {A : Config n} {a C : ℝ}

theorem flat_factor (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) (z : LoopSlot n) (b : Bool)
    (h : z.long = true → b = true) :
    ‖z.read A‖ ≤ if b then 1 else 4*(n:ℝ)⁻¹^2 := by
  split
  · exact loop_absolute _ _
  next e =>
    cases z with
    | winding => exact (e (h rfl)).elim
    | localSquare x p i j _ k =>
      rw [LoopSlot.read,Complex.norm_real,Real.norm_eq_abs]
      exact (based_chord _ _ _).trans (flat_plaquette q (endSite p x) i j)

theorem flat_first (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) (t : RootedTerm n) :
    ‖(t.eval A).first‖ ≤ if (t.eval A).winding then 1 else 4*(n:ℝ)⁻¹^2 :=
  flat_factor q t.first _ (fun h => by simp [RootedTerm.eval,hasWinding,h])

theorem flat_second (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) (t : RootedTerm n)
    (z : ℂ) (p : (t.eval A).second = some z) :
    ‖z‖ ≤ if (t.eval A).winding then 1 else 4*(n:ℝ)⁻¹^2 := by
  change t.second.map (LoopSlot.read A) = some z at p
  obtain ⟨y,e,rfl⟩ := Option.map_eq_some_iff.mp p
  exact flat_factor q y _ (fun h => by simp [RootedTerm.eval,hasWinding,e,h])

def ConnectedRows.vacuum (r : ConnectedRows n C a)
    (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    TaylorRows n C 1 4 (a/2) where
  α := r.α
  R := r.R
  t := fun i j l => (r.t i j l).eval A
  c := rootRate a
  hc := (rootRate_pos r.ha).le
  hr := min_le_right _ _
  ha := half_pos r.ha
  hA := r.hC
  hB := le_rfl
  hC := by norm_num
  first := fun i j l => flat_first q (r.t i j l)
  second := fun i j l => flat_second q (r.t i j l)
  long := fun i j l => (r.t i j l).long
  left := fun i => (Finset.sum_le_sum fun j _ =>
    rooted_sum r.ha A i j (r.R i j) (r.t i j) (r.span i j)).trans (r.left i)
  right := fun j => (Finset.sum_le_sum fun i _ =>
    rooted_sum r.ha A i j (r.R i j) (r.t i j) (r.span i j)).trans (r.right j)

def vacuumPrice (C a : ℝ) := rowPrice C 1 4 (a/2)

def vacuumStationary (r : ConnectedRows n C a)
    (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) (b : 2*4 ≤ n) :
    Stationary (r.read A) (vacuumPrice C a) :=
  fromRows (r.vacuum q) (by exact_mod_cast b)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_factor
#print axioms XuGap.MagneticGrid.flat_first
#print axioms XuGap.MagneticGrid.flat_second
