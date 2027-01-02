import ExactContacts.FluxSheet

/-! # The center correction has identity adjoint action -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

theorem center_mem (k : ℤ) : SU (centralMinus ^ k) := by
  rw [←gamma1_sq]
  exact suSubgroup.zpow_mem (suSubgroup.pow_mem gamma1_SU _) _

def signLink (k : ℤ) : SU2 := special (centralMinus ^ k) (center_mem k)

theorem unit_sign (k : ℤ) : unitaryLink (signLink k) = centralMinus ^ k :=
  special_unit _ _

theorem two_signs (k : ℤ) : centralMinus ^ k = 1 ∨ centralMinus ^ k = centralMinus := by
  have a : centralMinus ^ k = centralMinus ^ (k % 2) := by
    calc
      _ = centralMinus ^ (k % 2 + 2 * (k / 2)) :=
        congrArg (fun i : ℤ => centralMinus ^ i) (Int.emod_add_ediv k 2).symm
      _ = _ := by
        rw [zpow_add,zpow_mul,show centralMinus ^ (2:ℤ) = 1 from centralMinus_sq,one_zpow,mul_one]
  rcases Int.emod_two_eq_zero_or_one k with u|u
  · exact .inl (by rw [a,u,zpow_zero])
  exact .inr (by rw [a,u,zpow_one])

theorem adjoint_sign (k : ℤ) (g : SU2) (a b : Fin 3) :
    adjColor (signLink k * g) a b = adjColor g a b := by
  have p : fundamental (signLink k * g) = ((centralMinus ^ k : U) : Mat) * fundamental g := rfl
  unfold adjColor
  rcases two_signs k with h|h
  · rw [p,h,Units.val_one,one_mul]
  · have e : fundamental (signLink k * g) = -fundamental g := by
      rw [p,h,show (centralMinus : Mat) = -1 from rfl,neg_mul,one_mul]
    simp only [e,mul_neg,neg_mul,star_neg,neg_neg]

end ExactContacts.FluxShift
