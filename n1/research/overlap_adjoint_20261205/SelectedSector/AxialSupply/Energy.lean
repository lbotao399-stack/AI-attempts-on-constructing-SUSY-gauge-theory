import AxialSupply.Swap

/-! Averaging over all lifted roots gives an exact factor of the side length per transverse direction. -/
namespace XuGap.AxialSupply
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open Step17Source.Occupied.Marked (actualOldRawPatchUnit432 ActualOldRawPatchEdge432 ActualOldRawPatchFace432)
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
open AxialCopies (distance relative triangle left_iso right_iso unit_chord)
open scoped Classical

theorem ignores (a x : Box p) (j : Fin 4) (t : Fin p) :
    clip j.val (update a j t) x = clip j.val a x := by
  funext k
  by_cases e : k = j
  · simp [e,clip]
  simp [clip,e]

theorem ignores_cost (a x : Box p) (i j : Fin 4) (t : Fin p) :
    cost R b U j.val (update a j t) x i = cost R b U j.val a x i := by
  simp only [cost,partialFrame,ignores]

def energy (p s : ℕ) (i : Fin 4) := ∑ a : Box p, ∑ x, cost R b U s a x i

def charge (p : ℕ) (i j : Fin 4) :=
  (Fintype.card (Box p) : ℝ) * (p:ℝ) * ∑ x : Box p, price R b U x i j

theorem starts (p : ℕ) (i : Fin 4) : energy R b U p (i.val+1) i = 0 := by
  simp [energy,fresh]

theorem next (p : ℕ) {i j : Fin 4} (h : i < j) :
    energy R b U p (j.val+1) i ≤ energy R b U p j.val i + charge R b U p i j := by
  unfold energy charge
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
    move R b U (p:=p) a x h) (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [count_root j (fun a x : Box p => cost R b U j.val a x i)
    (fun a x t => ignores_cost R b U a x i j t)]
  rw [count_site j (fun x : Box p => price R b U x i j)]
  simp [mul_assoc]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.ignores
#print axioms XuGap.AxialSupply.ignores_cost
#print axioms XuGap.AxialSupply.energy
#print axioms XuGap.AxialSupply.charge
#print axioms XuGap.AxialSupply.starts
#print axioms XuGap.AxialSupply.next
