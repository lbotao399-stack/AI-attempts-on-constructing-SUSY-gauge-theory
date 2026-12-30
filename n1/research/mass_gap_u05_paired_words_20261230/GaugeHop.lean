import LatticeMove.ReflectPoly
import PairedWords.CloverBox
import PairedWords.Baryon

/-! Ordinary untwisted change of frame on a directed link and the four leaves of the clover. -/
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

theorem gauge_at (x : Site n) (μ : Fin 4) :
    gauge ∅ g U (x,μ) = g x * U (x,μ) * (g (advance x μ))⁻¹ := by
  simp [TwistedVacuum.gauge,glue]

theorem gauge_edge (x : Site n) (s : Step) :
    edge (gauge ∅ g U) x s = fundamental (g x) * edge U x s * star (fundamental (g (move x s))) := by
  rcases s with ⟨μ,_|_⟩ <;>
    simp [edge,move,gauge_at,fund_mul,fund_inv,star_mul,LatticeMove.advance_retreat,mul_assoc]

theorem gauge_path (x : Site n) (s t : Step) :
    leaf (gauge ∅ g U) x s t = fundamental (g x) * leaf U x s t * star (fundamental (g x)) := by
  have he : move (move (move (move x s) t) (srev s)) (srev t) = x := by
    rw [move_comm _ t (srev s),move_srev,move_srev]
  simp only [leaf,holonomy,gauge_edge,he,mul_one]
  have c (u : SU2) (M : Mat2) : star (fundamental u) * (fundamental u * M) = M := by
    rw [← mul_assoc,fund_unitaryL,one_mul]
  simp only [mul_assoc,c]

theorem gauge_clover (x : Site n) (ρ σ : Fin 4) :
    clover (gauge ∅ g U) x ρ σ = fundamental (g x) * clover U x ρ σ * star (fundamental (g x)) := by
  simp only [clover_leaves,gauge_path,star_mul,star_star,mul_smul_comm,smul_mul_assoc,
    mul_add,mul_sub,sub_mul,add_mul,mul_assoc]

#print axioms PairedWords.gauge_at
#print axioms PairedWords.gauge_edge
#print axioms PairedWords.gauge_path
#print axioms PairedWords.gauge_clover

end PairedWords
end
