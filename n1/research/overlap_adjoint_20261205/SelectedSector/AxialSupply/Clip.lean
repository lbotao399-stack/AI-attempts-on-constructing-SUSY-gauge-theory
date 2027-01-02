import AxialSupply.Align

/-! Partial axial frames use the first s coordinates of the root and the remaining coordinates of the endpoint. -/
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

def clip (s : ℕ) (a x : Box p) : Box p := fun i => if i.val < s then a i else x i

def partialFrame (s : ℕ) (a x : Box p) := frame R b U (clip s a x) x

theorem slide {x : Box p} {j : Fin 4} (a : Box p) (h : room x j) :
    partialFrame R b U (j.val+1) a (up x j) =
      partialFrame R b U (j.val+1) a x * U (site R b x,j) := by
  have same : clip (j.val+1) a (up x j) = clip (j.val+1) a x := by
    funext i
    by_cases e : i = j
    · simp [clip,e]
    simp [clip,stay x e]
  rw [partialFrame,same]
  apply aligned R b U h
  intro i hi
  simp [clip,show ¬i.val < j.val+1 by omega]

def cost (s : ℕ) (a x : Box p) (i : Fin 4) : ℝ :=
  if room x i then
    distance (partialFrame R b U s a x * U (site R b x,i)) (partialFrame R b U s a (up x i))
  else 0

def price (x : Box p) (i j : Fin 4) : ℝ :=
  if room x i ∧ room x j then chord (plaquetteGroup U (site R b x) i j) else 0

theorem fresh (a x : Box p) (i : Fin 4) : cost R b U (i.val+1) a x i = 0 := by
  unfold cost
  split
  · rename_i h
    rw [slide R b U a h,← relative,mul_inv_cancel,unit_chord]
  rfl

theorem price_nonneg (x : Box p) (i j : Fin 4) : 0 ≤ price R b U x i j := by
  unfold price
  split
  · exact Real.sqrt_nonneg _
  exact le_rfl

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.clip
#print axioms XuGap.AxialSupply.partialFrame
#print axioms XuGap.AxialSupply.slide
#print axioms XuGap.AxialSupply.cost
#print axioms XuGap.AxialSupply.price
#print axioms XuGap.AxialSupply.fresh
#print axioms XuGap.AxialSupply.price_nonneg
