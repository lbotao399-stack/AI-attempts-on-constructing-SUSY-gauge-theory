import BoundaryWords.PacketCost

/-! A polynomial bound on the moment controls the heat parameter through a logarithm. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}
variable {A : ∀ N, Config (tr.size i N) → Obs (tr.size i N)}

theorem pairs_grow (tr : Trajectory) (i : ℕ) :
    Grows tr (fun N => (pairCount (tr.size i N):ℝ)) := by
  have g := ((((growth_sites tr i).pow 4).mul (growth_const tr 3)).mul (growth_const tr 2))
  simpa [pairCount,Site,Fintype.card_prod,pow_succ'] using g

theorem time_cost (q : Reference tr i M) (h : Grows tr (relCost tr i M A)) (r : ℝ) :
    Grows tr (fun N => 1 + requirement (tr.β i N) (M N)
      (r*‖denominatorA tr i N‖) (A N)) := by
  have a := (pairs_grow tr i).mul q.inverse
  have b := (growth_const tr 10).add ((growth_const tr 14).mul (h.mul (growth_const tr r⁻¹)))
  have t := (growth_const tr 1).add (a.mul b)
  convert t using 1
  funext N
  simp only [requirement,relCost,div_eq_mul_inv,mul_inv_rev,mul_assoc]

#print axioms BoundaryWords.pairs_grow
#print axioms BoundaryWords.time_cost

end BoundaryWords
end
