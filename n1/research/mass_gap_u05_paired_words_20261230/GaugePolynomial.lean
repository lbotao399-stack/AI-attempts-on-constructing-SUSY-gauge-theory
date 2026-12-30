import PairedWords.GaugeRows
import PairedWords.GaugeColor

/-! Frame change for every invariant raw polynomial, with its own dimension factors. -/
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
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n)

theorem factor_gauge (x : Site n) (p : Factor) :
    factorAt (gauge ∅ g U) x p =
      ∑ b, adMatrix (g x) p.2 b • changeSlots g (factorAt U x (p.1,b)) := by
  rcases p with ⟨l,a⟩
  cases l with
  | curv ds ρ σ =>
    simp only [factorAt,color_gauge,colors,Matrix.mulVec,dotProduct,map_sum,
      AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_smul,map_smul,map_one]
  | gluino ds α => exact gauge_row g U ds x α a

theorem poly_intertwine (a : ℝ) (x : Site n) :
    polyAt a (gauge ∅ g U) x =
    (changeSlots g).comp ((polyAt a U x).comp (turn (g x))) := by
  refine FreeAlgebra.hom_ext (funext fun p => ?_)
  simp only [Function.comp_apply,AlgHom.comp_apply,LatticeGap.turn,FreeAlgebra.lift_ι_apply,
    map_sum,map_smul,polyAt,factor_gauge,Finset.smul_sum,adMatrix]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem poly_gauge (a : ℝ) (x : Site n) {P : Raw} {d : ℕ} (h : P ∈ polyDim d) :
    polyAt a (gauge ∅ g U) x P = changeSlots g (polyAt a U x P) := by
  rw [poly_intertwine,AlgHom.comp_apply,AlgHom.comp_apply,h.2]

#print axioms PairedWords.factor_gauge
#print axioms PairedWords.poly_intertwine
#print axioms PairedWords.poly_gauge

end PairedWords
end
