import TwistedVacuum.Channel
import TwistedVacuum.Monomial
import TwistedVacuum.Edges

/-! Identify all lattice sites and modes with the lower half and a reflected copy. -/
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

abbrev Lower (n : ℕ) (a : Fin 4) := {x : Site n // low a x}

abbrev Mode (n : ℕ) (a : Fin 4) := Lower n a × Local

def reflectPair (a : Fin 4) (j : Local) : Local := (mateSpin a j.1,j.2)

theorem reflect_pair_twice (a : Fin 4) (j : Local) :
    reflectPair a (reflectPair a j) = j := by simp [reflectPair,mate_involutive]

def sites (hn : EvenBox n) (a : Fin 4) : (Bool × Lower n a) ≃ Site n where
  toFun z := if z.1 then reflect a z.2.val else z.2.val
  invFun x := if h : low a x then (false, ⟨x,h⟩)
    else (true,⟨reflect a x,(opposite hn a x).mpr h⟩)
  left_inv z := by
    rcases z with ⟨b,x⟩
    cases b
    · simp [x.property]
    · simp [reflected_high hn x.property,reflect_twice]
  right_inv x := by
    by_cases h : low a x <;> simp [h,reflect_twice]

def slots (hn : EvenBox n) (a : Fin 4) : (Bool × Mode n a) ≃ Slot n where
  toFun z := (sites hn a (z.1,z.2.1), if z.1 then reflectPair a z.2.2 else z.2.2)
  invFun z :=
    let i := (sites hn a).symm z.1
    (i.1,i.2,if i.1 then reflectPair a z.2 else z.2)
  left_inv z := by
    rcases z with ⟨b,x,j⟩
    cases b <;> simp [reflect_pair_twice]
  right_inv z := by
    have e : ((sites hn a).symm z.1).1 = true ∨ ((sites hn a).symm z.1).1 = false := by
      cases ((sites hn a).symm z.1).1 <;> simp
    rcases e with h|h <;> simp only [Prod.mk.eta,Equiv.apply_symm_apply] <;>
      simp [h,reflect_pair_twice]

def modePhase (z : Bool × Mode n a) : ℂ :=
  if z.1 then phaseSpin a z.2.2.1 else 1

theorem mode_unit (z : Bool × Mode n a) : modePhase z * conj (modePhase z) = 1 := by
  unfold modePhase
  split <;> simp [phase_unit]

#print axioms TwistedVacuum.Lower
#print axioms TwistedVacuum.Mode
#print axioms TwistedVacuum.reflectPair
#print axioms TwistedVacuum.reflect_pair_twice
#print axioms TwistedVacuum.sites
#print axioms TwistedVacuum.slots
#print axioms TwistedVacuum.modePhase
#print axioms TwistedVacuum.mode_unit

end TwistedVacuum
end
