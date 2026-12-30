import TwistedVacuum.GaugeFrame
import TwistedVacuum.Covariant

/-! The two onsite pair operators are gauge invariant before exponentiation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

theorem color_real (u : SU2) : (adMatrix u)ᵀ = star (adMatrix u) := by
  ext i j
  simp [adMatrix,Matrix.star_apply]

theorem local_change (F : Fermions (Slot n) A) (g : Site n → SU2) (p : Bool)
    (x : Site n) (i : Fin 4) (c : Fin 3) :
    letter (rebase F (gaugeFrame g)) (p,x,i,c) =
      blend (fun j => adMatrix (g x) j c) (fun j => letter F (p,x,i,j)) := by
  rw [rebase_letter,blend,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · simp [frame_entry,blend]
    · intro j _ h
      simp [frame_entry,h]
    · simp
  · intro y _ h
    simp [frame_entry,h.symm]
  · simp

theorem local_contraction (F : Fermions (Slot n) A) (g : Site n → SU2) (p : Bool)
    (x : Site n) (i j : Fin 4) :
    (∑ c, letter (rebase F (gaugeFrame g)) (p,x,i,c) *
      letter (rebase F (gaugeFrame g)) (p,x,j,c)) =
        ∑ c, letter F (p,x,i,c) * letter F (p,x,j,c) := by
  simp_rw [local_change]
  apply blend_contraction
  rw [color_real,adjoint_unitaryR]

theorem initial_invariant (F : Fermions (Slot n) A) (g : Site n → SU2) :
    initial (rebase F (gaugeFrame g)) = initial F := by
  unfold initial createPair
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (local_contraction F g true x 2 3) (local_contraction F g false x 0 1)

theorem insertion_invariant (F : Fermions (Slot n) A) (g : Site n → SU2) :
    insertion (rebase F (gaugeFrame g)) = insertion F := by
  unfold insertion massPair
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (local_contraction F g true x 0 1) (local_contraction F g false x 2 3)

#print axioms TwistedVacuum.color_real
#print axioms TwistedVacuum.local_change
#print axioms TwistedVacuum.local_contraction
#print axioms TwistedVacuum.initial_invariant
#print axioms TwistedVacuum.insertion_invariant

end TwistedVacuum
end
