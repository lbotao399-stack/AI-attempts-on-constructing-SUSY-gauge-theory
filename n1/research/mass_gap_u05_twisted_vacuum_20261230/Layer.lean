import TwistedVacuum.Readout
import TwistedVacuum.Bounds

/-! Factorization with an unchanged pair of halves, before integration. -/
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
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


theorem split_cell (hn : EvenBox n) (β : ℝ) (a : Fin 4) (S : Axes) (U V : Config n)
    (x : Site n) (μ ν : Fin 4) (e : μ < ν) :
    cell β S (paste a U V) x μ ν = piece β a S U x μ ν *
      piece β a S V (mate a μ ν x) μ ν *
      tiles β a (board a U) (rotate a S (board a V)) x μ ν := by
  unfold piece tiles
  by_cases h : crossing a x μ ν
  · rw [mate_cross hn h,if_pos h,if_pos h,if_pos h,one_mul,one_mul]
    exact paste_on hn β S U V e.ne h
  · have t := mate_inside hn h
    rw [if_neg h,if_neg h,if_neg t.1,mul_one,paste_off β S U V e.ne h]
    by_cases l : low a x
    · rw [if_pos l, if_pos l, if_neg (fun w => t.2.mp w l),mul_one]
    · rw [if_neg l, if_neg l, if_pos (t.2.mpr l),one_mul]

theorem factor (hn : EvenBox n) (β : ℝ) (a : Fin 4) (S : Axes) (U V : Config n) :
    density β S (paste a U V) =
      exit (across β a) (rotate a S) (board a) (bulk β a S) U V := by
  rw [density_product, exit, bulk,bulk, across,← mate_product a (piece β a S V),
    ← allFaces_mul, ← allFaces_mul]
  exact allFaces_congr (split_cell hn β a S U V)

theorem factor_identity (hn : EvenBox n) (β : ℝ) (a : Fin 4) (S : Axes) (U V : Config n) :
    density β (S.erase a) (paste a U V) =
      cut (across β a) (board a) (bulk β a S) U V := by
  rw [factor hn β a,exit,rotate_erase,bulk_erase,bulk_erase,cut]

#print axioms TwistedVacuum.split_cell
#print axioms TwistedVacuum.factor
#print axioms TwistedVacuum.factor_identity

end TwistedVacuum
end
