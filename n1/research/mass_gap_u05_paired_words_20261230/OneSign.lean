import PairedWords.OneBack

/-! At the site seam, the antiperiodic sign of the extra hop cancels the seam sign of site reflection. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] (a : Fin 4)

theorem step_zero (j : Fin n) : wraps n 0 j = 0 :=
  wraps_unique (r := j.val) (by ring) (by omega) (by omega)

theorem step_back (j : Fin n) :
    wraps n (-1) j = if j.val = 0 then -1 else 0 := by
  split
  · apply wraps_unique (r := (n : ℤ)-1) <;> omega
  · apply wraps_unique (r := (j.val : ℤ)-1) <;> omega

theorem one_sign (x : Site n) :
    (LatticeMove.translate (minusUnit a)).sgn x = rsgn a x := by
  rw [translate_sgn,Finset.prod_eq_single a]
  · simp only [minusUnit,ite_true,turnSign,step_back,rsgn]
    split <;> norm_num
  · intro ν _ hn
    simp [minusUnit,hn,turnSign,step_zero]
  · simp

theorem rsign_on_site (x : Site n) : rsgn a (rsite a x) = rsgn a x := by
  simp only [rsgn,coord_rsite,ite_true]
  have h (j : Fin n) : j.val = 0 ↔ j = 0 := by simp
  simp only [h,neg_eq_zero]

#print axioms PairedWords.step_zero
#print axioms PairedWords.step_back
#print axioms PairedWords.one_sign
#print axioms PairedWords.rsign_on_site

end PairedWords
end
