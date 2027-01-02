import AxialSupply.Clip

/-! Compare neighboring transverse costs by the single intervening sorted plaquette. The estimate has coefficient one and needs no small-field condition. -/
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

omit [NeZero n] in
theorem compare (x y z : SU2) : |distance x z - distance y z| ≤ distance y x := by
  have a := triangle x y z
  rw [AxialCopies.reverse x y] at a
  have b := triangle y x z
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [NeZero n] in
theorem around (g h u v w t : SU2) :
    |distance (g*v*w) (h*t) - distance (g*u) h| ≤ chord (u*t*w⁻¹*v⁻¹) := by
  have a := compare (g*v*w) (g*u*t) (h*t)
  rw [right_iso] at a
  refine a.trans (le_of_eq ?_)
  rw [mul_assoc g u,mul_assoc g v,left_iso,← relative,mul_inv_rev,← mul_assoc]

theorem one_square {x : Box p} {i j : Fin 4} (a : Box p)
    (h : i < j) (hj : room x j) :
    |cost R b U (j.val+1) a (up x j) i - cost R b U (j.val+1) a x i| ≤
      price R b U x i j := by
  simp only [cost,price,free x h.ne]
  by_cases hi : room x i
  · rw [if_pos hi,if_pos hi,if_pos (And.intro hi hj),← square x h.ne,
      slide R b U a hj,slide R b U a ((free x h.ne').mpr hj),reaches R b hi,reaches R b hj]
    exact around _ _ _ _ _ _
  simp [hi]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.compare
#print axioms XuGap.AxialSupply.around
#print axioms XuGap.AxialSupply.one_square
