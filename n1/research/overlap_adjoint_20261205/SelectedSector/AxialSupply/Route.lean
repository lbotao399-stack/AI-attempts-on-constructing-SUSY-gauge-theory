import AxialSupply.Lift

/-! On the last active axis, a positive step either appends a forward link or cancels a final backward link. -/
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

theorem axis_more (j : Fin 4) (z : ℤ) (h : 0 ≤ z) :
    axisRoute j (z+1) = axisRoute j z ++ [.inl j] := by
  have e : (z+1).natAbs = z.natAbs + 1 := by omega
  simp only [axisRoute,e,if_neg (not_lt.mpr h),
    if_neg (show ¬z+1<0 by omega),List.replicate_succ']

theorem axis_less (j : Fin 4) (z : ℤ) (h : z < 0) :
    axisRoute j z = axisRoute j (z+1) ++ [.inr j] := by
  by_cases k : z = -1
  · subst z
    rfl
  have e : z.natAbs = (z+1).natAbs + 1 := by omega
  simp only [axisRoute,e,if_pos h,if_pos (show z+1<0 by omega),List.replicate_succ']

theorem append_last {v w : LiftVector} {j : Fin 4} {s : Step}
    (eq : ∀ i, i ≠ j → w i = v i)
    (tail : ∀ i, j < i → v i = 0)
    (last : axisRoute j (w j) = axisRoute j (v j) ++ [s]) :
    canonicalRoute w = canonicalRoute v ++ [s] := by
  have zero : ∀ i, j < i → axisRoute i (v i) = [] := by
    intro i h
    rw [tail i h]
    rfl
  fin_cases j
  · change axisRoute 0 (w 0) = axisRoute 0 (v 0) ++ [s] at last
    rw [canonicalRoute,canonicalRoute,last,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide)]
    simp
  · change axisRoute 1 (w 1) = axisRoute 1 (v 1) ++ [s] at last
    rw [canonicalRoute,canonicalRoute,last,eq 0 (by decide),eq 2 (by decide),eq 3 (by decide),zero 2 (by decide),zero 3 (by decide)]
    simp [List.append_assoc]
  · change axisRoute 2 (w 2) = axisRoute 2 (v 2) ++ [s] at last
    rw [canonicalRoute,canonicalRoute,last,eq 0 (by decide),eq 1 (by decide),eq 3 (by decide),zero 3 (by decide)]
    simp [List.append_assoc]
  · change axisRoute 3 (w 3) = axisRoute 3 (v 3) ++ [s] at last
    rw [canonicalRoute,canonicalRoute,last,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)]
    simp only [List.append_assoc]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.axis_more
#print axioms XuGap.AxialSupply.axis_less
#print axioms XuGap.AxialSupply.append_last
