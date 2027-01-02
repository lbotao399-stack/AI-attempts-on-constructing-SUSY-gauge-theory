import AxialSupply.Line

/-! At the reference slice the previous partial frame is recovered. Transverse motion then uses only the prices on that coordinate line. -/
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

theorem slice_clip {a x : Box p} {j : Fin 4} (h : x j = a j) :
    clip (j.val+1) a x = clip j.val a x := by
  funext k
  by_cases e : k = j
  · simp [clip,e,h]
  have a' : k.val < j.val+1 ↔ k.val < j.val := by omega
  simp only [clip,a']

theorem reset {a x : Box p} {i j : Fin 4} (h : i < j) (e : x j = a j) :
    cost R b U (j.val+1) a x i = cost R b U j.val a x i := by
  have f : up x i j = a j := (stay _ h.ne').trans e
  simp only [cost,partialFrame,slice_clip e,slice_clip f]

theorem move (a x : Box p) {i j : Fin 4} (h : i < j) :
    cost R b U (j.val+1) a x i ≤ cost R b U j.val a (update x j (a j)) i +
      ∑ t, price R b U (update x j t) i j := by
  let f := fun t => cost R b U (j.val+1) a (update x j t) i
  let c := fun t => price R b U (update x j t) i j
  have d (t : Fin p) (ht : t.val+1 < p) : |f (increase t) - f t| ≤ c t := by
    have hv : room (update x j t) j := by simpa [room] using ht
    have eq : up (update x j t) j = update x j (increase t) := by simp [up]
    have w := one_square R b U a h hv
    rw [eq] at w
    exact w
  have out := line f c (fun _ => price_nonneg _ _ _ _ _ _) d (x j) (a j)
  unfold f at out
  rw [Function.update_eq_self,reset R b U h (Function.update_self j (a j) x)] at out
  exact out

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.slice_clip
#print axioms XuGap.AxialSupply.reset
#print axioms XuGap.AxialSupply.move
