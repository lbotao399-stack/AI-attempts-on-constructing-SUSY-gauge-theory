import BoundaryWords.FastMatrix

/-! The positive auxiliary moments of translated reflection packets grow at most polynomially relative to the sharp vacuum. -/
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

def relCost (tr : Trajectory) (i : ℕ) (M : ℕ → ℝ)
    (P : ∀ N, Config (tr.size i N) → Obs (tr.size i N)) (N : ℕ) : ℝ :=
  seaCost (tr.β i N) (M N) (P N) / ‖denominatorA tr i N‖

theorem one_cost (q : Reference tr i M) :
    Grows tr (relCost tr i M (fun _ => 1)) := by
  apply q.partition.mono
  filter_upwards [q.mass] with N h
  rw [relCost,seaCost_one (tr.lattice i N).even h.1 h.2]
  exact ⟨by positivity,le_rfl⟩

theorem packet_inserted (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w w' : Word) :
    packet D i N μ w w' = inserted D i N
      (shiftList (PairedWords.delta tr μ N) (doubled D μ w w')) := by
  simp only [packet,inserted,shiftList,liftField,List.map_map]
  rfl

theorem packet_cost (q : Reference tr i M) (h : Powers D i M K)
    (μ : Fin 4) (w w' : Word) :
    Grows tr (relCost tr i M (fun N => packet D i N μ w w')) := by
  let L := doubled D μ w w'
  apply (q.partition.mul ((growth_scale tr).pow (costOf K (original L)))).mono
  filter_upwards [q.mass,h.words μ (original L)] with N e u
  have a := u 1
  simp only [shifted_original,one_smul,zero_depth,pow_zero,mul_one] at a
  rw [relCost,packet_inserted]
  refine ⟨div_nonneg (seaCost_pos _ _ _) (norm_nonneg _),?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (seaCost_sup (tr.lattice i N).even (inserted_good D i N _)
    e.1 e.2 a _) (norm_nonneg _)

#print axioms BoundaryWords.relCost
#print axioms BoundaryWords.one_cost
#print axioms BoundaryWords.packet_inserted
#print axioms BoundaryWords.packet_cost

end BoundaryWords
end
