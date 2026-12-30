import TwistedVacuum.Result

/-! Half-period change of chart on sites. The origin moves by an integral number of lattice steps. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}


def half (h : EvenBox n) (j : Fin n) : Fin n :=
  ⟨if j.val < n/2 then j.val + n/2 else j.val - n/2,by
    have := h.twice
    split <;> omega⟩

theorem half_half (h : EvenBox n) (j : Fin n) : half h (half h j) = j := by
  have := h.twice
  ext
  simp only [half]
  split_ifs <;> omega

theorem half_rev (h : EvenBox n) (j : Fin n) :
    half h j.rev = (half h j).rev := by
  have := h.twice
  ext
  simp only [half,Fin.val_rev]
  split_ifs <;> omega

def roll (h : EvenBox n) (a : Fin 4) (x : Site n) : Site n :=
  (if a=0 then half h x.1 else x.1,
   if a=1 then half h x.2.1 else x.2.1,
   if a=2 then half h x.2.2.1 else x.2.2.1,
   if a=3 then half h x.2.2.2 else x.2.2.2)

theorem coord_roll (h : EvenBox n) (a : Fin 4) (x : Site n) (μ : Fin 4) :
    coord (roll h a x) μ = if a = μ then half h (coord x μ) else coord x μ := by
  fin_cases μ <;> simp [roll,coord]

theorem roll_twice (h : EvenBox n) (a : Fin 4) (x : Site n) :
    roll h a (roll h a x) = x := by
  apply by_coord
  intro μ
  simp only [coord_roll]
  split <;> simp [half_half]

def rollSites (h : EvenBox n) (a : Fin 4) : Equiv.Perm (Site n) :=
  ⟨roll h a, roll h a, roll_twice h a, roll_twice h a⟩

theorem roll_reflect (h : EvenBox n) (a : Fin 4) (x : Site n) :
    roll h a (reflect a x) = reflect a (roll h a x) := by
  apply by_coord
  intro μ
  simp only [coord_roll,coord_reflect]
  split <;> simp [half_rev]

theorem roll_side (h : EvenBox n) (a : Fin 4) (x : Site n) :
    low a (roll h a x) ↔ ¬ low a x := by
  have := h.twice
  simp only [low,coord_roll,ite_true,half]
  split <;> omega

#print axioms PairedWords.half
#print axioms PairedWords.half_half
#print axioms PairedWords.half_rev
#print axioms PairedWords.roll
#print axioms PairedWords.coord_roll
#print axioms PairedWords.roll_twice
#print axioms PairedWords.rollSites
#print axioms PairedWords.roll_reflect
#print axioms PairedWords.roll_side

end PairedWords
end
