import NativeFlow.Slots

/-! Pair any family of linear observations with the actual finitely supported polynomial. This uses no choice of a unique index for a derivative. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap (polyAt Obs)
namespace NativeFlow

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
variable {d : ℕ}

def pair (g : List (Fin 4) → Raw →ₗ[ℂ] Y) : Native →ₗ[ℂ] Y :=
  Finsupp.lsum ℂ g

theorem evaluate (g : List (Fin 4) → Raw →ₗ[ℂ] Y) (u : Native) :
    pair g u = u.sum fun γ P => g γ P := Finsupp.lsum_apply ℂ g u

theorem at_list (g : List (Fin 4) → Raw →ₗ[ℂ] Y) (J : Label →ₗ[ℂ] Raw)
    (x : Rows Field Unit d) :
    pair g (emit J d x) =
      ∑ j : Index Unit d, g (directions j) (J (takeLabel (field j) (x j))) := by
  rw [emit,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Finsupp.lsum_single ℂ g (directions j) (J (takeLabel (field j) (x j)))

theorem at_label (g : List (Fin 4) → Raw →ₗ[ℂ] Y) (F : Terminal)
    (x : Rows Field Unit d) :
    pair g (emit (pack F d) d x) =
      ∑ j : Index Unit d, g (directions j) (F (field j) (x j)) := by
  rw [at_list]
  exact Finset.sum_congr rfl fun j _ => by rw [packet F (small j)]

end NativeFlow

#print axioms NativeFlow.evaluate
#print axioms NativeFlow.at_list
#print axioms NativeFlow.at_label
