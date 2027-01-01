import TargetWardExponential.Wall

/-! One ordered pair of distinct slots suffices even with unboundedly small time separation. The ordering belongs to the test, independently of parity. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
open TargetContactJets TargetPlaneJets
open scoped ContDiff
variable {ι : Type*} {d : ι → ℕ}
open Step16Joint
variable {n : ℕ} {i j : Fin (n+1)} {f : Local n → ℂ}

def timeGap (k : Fin 4) (i j : Fin (n+1)) : Local n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (finProdFinEquiv (k,i)) : Local n →L[ℝ] ℝ) -
  (ContinuousLinearMap.proj (finProdFinEquiv (k,j)) : Local n →L[ℝ] ℝ)

theorem time_order (k : Fin 4) (d : i ≠ j)
    (a : ∀ y, f y ≠ 0 → positionBlock y i k ≤ positionBlock y j k) :
    OneSide f := by
  refine ⟨timeGap k i j,unitAxis (finProdFinEquiv (k,i)),?_,?_,?_⟩
  · have z : finProdFinEquiv (k,j) ≠ finProdFinEquiv (k,i) :=
      fun h => d (congrArg Prod.snd (finProdFinEquiv.injective h.symm))
    simp [timeGap,unitAxis,Pi.single_eq_of_ne z]
  · intro x
    simp [timeGap,together]
  intro y h
  by_contra t
  exact (not_lt.mpr (a y t)) (sub_pos.mp h)

theorem opposite_sides (k : Fin 4) (d : i ≠ j) {t : ℝ}
    (a : ∀ y, f y ≠ 0 → positionBlock y i k ≤ t ∧ t ≤ positionBlock y j k) :
    OneSide f :=
  time_order k d (fun y h => (a y h).1.trans (a y h).2)

end
end TargetWardExponential

#print axioms TargetWardExponential.timeGap
#print axioms TargetWardExponential.time_order
#print axioms TargetWardExponential.opposite_sides
