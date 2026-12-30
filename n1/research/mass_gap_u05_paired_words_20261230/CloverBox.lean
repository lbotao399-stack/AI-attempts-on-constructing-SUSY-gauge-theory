import PairedWords.Patch

/-! Locality of the four oriented clover paths with physical generators. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}
open LatticeMove XuGap.ActualMicroscopicRowsU01
variable {D r : ℕ} {x y z : Site n} {U V : Config n}

theorem OnLinks.out (h : OnLinks (patch x D) U V) (hd : 1 ≤ D) (μ : Fin 4) :
    U (x,μ) = V (x,μ) :=
  h _ (patch_self x D) μ (patch_raise hd (patch_forward x μ))

theorem OnLinks.back (h : OnLinks (patch x D) U V) (hd : 1 ≤ D) (μ : Fin 4) :
    U (retreat x μ,μ) = V (retreat x μ,μ) := by
  apply h _ (patch_raise hd (patch_back x μ))
  rw [advance_retreat]
  exact patch_self x D

theorem patch_move (x : Site n) (s : Step) : move x s ∈ patch x 1 := by
  rw [move]
  split
  · exact patch_forward x _
  · exact patch_back x _

theorem local_path (w : List Step) (h : OnLinks (patch x D) U V) (hd : w.length ≤ D) :
    holonomy U x w = holonomy V x w := by
  induction w generalizing x D with
  | nil => rfl
  | cons s l ih =>
    rw [holonomy,holonomy,ih (h.smaller (patch_move x s) (d := l.length) (by simpa [Nat.add_comm] using hd))
      le_rfl]
    have hd' : 1 ≤ D := by simp at hd; omega
    rw [edge,edge,h.out hd',h.back hd']

theorem local_curvature (h : OnLinks (patch x D) U V) (hd : 4 ≤ D)
    (ρ σ : Fin 4) (a : Fin 3) : curvatureCoord U x ρ σ a = curvatureCoord V x ρ σ a := by
  have he (p : Fin 4) : holonomy U x (cloverLeaves ρ σ p) = holonomy V x (cloverLeaves ρ σ p) := by
    apply local_path _ h
    exact le_trans (show (cloverLeaves ρ σ p).length ≤ 4 by fin_cases p <;> exact le_rfl) hd
  simp only [curvatureCoord,clover,he]

#print axioms PairedWords.OnLinks.out
#print axioms PairedWords.OnLinks.back
#print axioms PairedWords.patch_move
#print axioms PairedWords.local_path
#print axioms PairedWords.local_curvature

end PairedWords
end
