import AxialSupply.Energy

/-! The six sorted direction pairs exhaust the four telescopes. No dimension factor is lost. -/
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

theorem four (E : ℕ → Fin 4 → ℝ) (C : Fin 4 → Fin 4 → ℝ)
    (hz : ∀ i, E (i.val+1) i = 0)
    (hs : ∀ i j, i < j → E (j.val+1) i ≤ E j.val i + C i j) (i : Fin 4) :
    E 4 i ≤ ∑ j, if i < j then C i j else 0 := by
  have h0 : E 1 0 = 0 := hz 0
  have h1 : E 2 1 = 0 := hz 1
  have h2 : E 3 2 = 0 := hz 2
  have h3 : E 4 3 = 0 := hz 3
  have h01 : E 2 0 ≤ E 1 0 + C 0 1 := hs 0 1 (by decide)
  have h02 : E 3 0 ≤ E 2 0 + C 0 2 := hs 0 2 (by decide)
  have h03 : E 4 0 ≤ E 3 0 + C 0 3 := hs 0 3 (by decide)
  have h12 : E 3 1 ≤ E 2 1 + C 1 2 := hs 1 2 (by decide)
  have h13 : E 4 1 ≤ E 3 1 + C 1 3 := hs 1 3 (by decide)
  have h23 : E 4 2 ≤ E 3 2 + C 2 3 := hs 2 3 (by decide)
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp (config := { decide := true }) <;> linarith

def sorted (p : ℕ) :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ x : Box p, if i < j then price R b U x i j else 0

theorem all_axes (p : ℕ) :
    (∑ i, energy R b U p 4 i) ≤
    (Fintype.card (Box p) : ℝ) * (p:ℝ) * sorted R b U p := by
  refine (Finset.sum_le_sum fun i _ => four (energy R b U p) (charge R b U p)
      (starts R b U p) (fun _ _ h => next R b U p h) i).trans (le_of_eq ?_)
  unfold sorted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h,charge]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.four
#print axioms XuGap.AxialSupply.sorted
#print axioms XuGap.AxialSupply.all_axes
