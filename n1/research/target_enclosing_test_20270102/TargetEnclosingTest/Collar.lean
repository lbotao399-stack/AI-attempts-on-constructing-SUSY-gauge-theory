import TargetEnclosingTest.Neighborhood
import TargetEnclosingTest.Reading

/-! Exact collar geometry and the vanishing of the test needed for off-insertion conservation. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
variable {A : Finset J} {x : J → E4} {r : ℝ} (p : 0 < r) (a : I4 → ℂ)

def tensor (A : Finset J) (x : J → E4) {r : ℝ} (p : 0 < r) (a : I4 → ℂ) :=
  C (potential A x p a)

def plateau (A : Finset J) (x : J → E4) {r : ℝ} (p : 0 < r)
    (a : I4 → ℂ) (j : I4) : Tst := a j • cutoff A x p

theorem distant (s : Cross A x r) {i j k : I4} {y : E4}
    (h : y ∈ tsupport (tensor A x p a i j k)) :
    ∀ u, r/8 ≤ dist y (x u) := by
  intro u
  by_contra! q
  obtain ⟨_,b⟩ := constant_near p s (y := y) ⟨u,q⟩
  exact (flat_near p a b).support i j k h

theorem band {i j k : I4} {y : E4} (h : y ∈ tsupport (tensor A x p a i j k)) :
    ∃ u ∈ A, dist y (x u) ≤ r/4 := by
  by_contra! b
  exact (flat_near p a (zero_away p b)).support i j k h

theorem clearance (s : Cross A x r) {i j k : I4} {y z : E4}
    (h : y ∈ tsupport (tensor A x p a i j k)) {u : J} (b : dist z (x u) ≤ r/16) :
    r/16 ≤ dist y z := by
  linarith [(distant p a s h u).trans (dist_triangle y z (x u))]

theorem agrees (s : Cross A x r) {y : E4} (h : Near x r y) (j : I4) :
    y ∉ tsupport (w (potential A x p a) j - plateau A x p a j) := by
  obtain ⟨z,b⟩ := constant_near p s h
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(flat_near p a b).near,b] with v e u
  change w (potential A x p a) j v - a j * shape A x r v = 0
  rw [e.value,u,sub_self]

theorem collar (s : Cross A x r) (i j k : I4) :
    tsupport (tensor A x p a i j k) ⊆
      {y | (∀ u, r/8 ≤ dist y (x u)) ∧ ∃ u ∈ A, dist y (x u) ≤ r/4} :=
  fun _ h => ⟨distant p a s h,band p a h⟩

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.tensor
#print axioms TargetEnclosingTest.plateau
#print axioms TargetEnclosingTest.distant
#print axioms TargetEnclosingTest.band
#print axioms TargetEnclosingTest.clearance
#print axioms TargetEnclosingTest.agrees
#print axioms TargetEnclosingTest.collar
