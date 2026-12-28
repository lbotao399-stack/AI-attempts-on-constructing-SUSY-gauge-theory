import RootedPrice
import UniformGraph

/-!
# The graph for the actual finite curvature expansion from one coefficient norm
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

structure ConnectedRows (n : ℕ) [NeZero n] (C a : ℝ) where
  α : Type
  R : FullIndex n → FullIndex n → Finset α
  t : FullIndex n → FullIndex n → α → RootedTerm n
  ha : 0 < a
  hC : 0 ≤ C
  span : ∀ i j, ∀ l ∈ R i j, joins i j (t i j l)
  left : ∀ i, ∑ j, ∑ l ∈ R i j, (t i j l).cost a ≤ C
  right : ∀ j, ∑ i, ∑ l ∈ R i j, (t i j l).cost a ≤ C

def ConnectedRows.raw (r : ConnectedRows n C a) (A : Config n) :=
  stationaryRows r.R (fun i j l => (r.t i j l).eval A)

def ConnectedRows.read (r : ConnectedRows n C a) (A : Config n) :=
  spinAverage (r.raw A)

def ConnectedRows.taylor (r : ConnectedRows n C a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    TaylorRows n C 1 (chartPrice s) (a/2) where
  α := r.α
  R := r.R
  t := fun i j l => (r.t i j l).eval A
  c := rootRate a
  hc := (rootRate_pos r.ha).le
  hr := min_le_right _ _
  ha := half_pos r.ha
  hA := r.hC
  hB := le_rfl
  hC := (chart_positive s).le
  first := fun i j l => rooted_first q (r.t i j l)
  second := fun i j l => rooted_second q (r.t i j l)
  long := fun i j l => (r.t i j l).long
  left := fun i => (Finset.sum_le_sum fun j _ =>
    rooted_sum r.ha A i j (r.R i j) (r.t i j) (r.span i j)).trans (r.left i)
  right := fun j => (Finset.sum_le_sum fun i _ =>
    rooted_sum r.ha A i j (r.R i j) (r.t i j) (r.span i j)).trans (r.right j)

def connectedPrice (s : Selection) (C a : ℝ) := rowPrice C 1 (chartPrice s) (a/2)

def connectedStationary (r : ConnectedRows n C a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (b : 2*chartPrice s ≤ n) :
    Stationary (r.read A) (connectedPrice s C a) :=
  fromRows (r.taylor q) b

theorem connected_real (r : ConnectedRows n C a) (e : nativeReal (r.raw A)) :
    r.read A = r.raw A := average_fixed e

theorem connected_entries (r : ConnectedRows n C a) (A : Config n) (i j : FullIndex n) :
    r.raw A i j = ∑ l ∈ r.R i j,
      coefficientAt A (r.t i j l).coeff (r.t i j l).transport *
      ((r.t i j l).first.read A) *
      (((r.t i j l).second.map (LoopSlot.read A)).getD 1) := rfl

theorem connected_graph :
    ∃ p : PatchChoice, ∀ C a : ℝ, ∃ N, ∀ i l : ℕ, N ≤ l →
      ∀ (n : ℕ) [NeZero n], n = 32*3^i*3^l →
      ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ k,
      ∀ r : ConnectedRows n C a,
        Witness p.s p.c k (3^p.j) A (r.read A) (terminalGraph k A (r.read A)) := by
  obtain ⟨p⟩ := patch_choice
  refine ⟨p,?_⟩
  intro C a
  obtain ⟨N,h⟩ := extra_delay p (connectedPrice p.s C a) (chartPrice p.s)
  refine ⟨N,?_⟩
  intro i l b n _ side A q k r
  have e : p.late (connectedPrice p.s C a) (chartPrice p.s) n := by rw [side]; exact h i l b
  exact chosen_graph e q k (connectedStationary r q e.2.2)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.connected_real
#print axioms XuGap.MagneticGrid.connected_entries
#print axioms XuGap.MagneticGrid.connected_graph
