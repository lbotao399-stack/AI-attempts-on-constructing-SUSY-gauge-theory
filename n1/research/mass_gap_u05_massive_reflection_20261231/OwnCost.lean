import MassBridge.ActivePowers

/-! A single polynomial bound on the heat cost, divided by the same partition at both ends. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}
open LatticeDag.Symmetry
variable {e h j' : ℕ}

def ownCost (tr : Trajectory) (i : ℕ) (M : ℕ → ℝ)
    (P : ∀ N, Config (tr.size i N) → Obs (tr.size i N)) (N : ℕ) :=
  seaCost (tr.β i N) (M N) (P N) /
    ‖denominator (n:=tr.size i N) (tr.β i N) (M N)‖

theorem empty_cost (q : Window tr M) (i : ℕ) :
    Grows tr (ownCost tr i M (fun _ => 1)) := by
  apply (growth_const tr 1).mono
  filter_upwards [q.mass] with N h
  have e := (tr.lattice i N).even
  rw [ownCost,seaCost_one e h.1 h.2,div_self (norm_ne_zero_iff.mpr (same_nonzero e h.1 h.2 _))]
  exact ⟨zero_le_one,le_rfl⟩

theorem placed_cost (q : Window tr M) (h : Powers D i M K)
    (μ : Fin 4) (w w' : Word) :
    Grows tr (ownCost tr i M (fun N => packet D i N μ w w')) := by
  let L := doubled D μ w w'
  apply ((growth_scale tr).pow (costOf K (original L))).mono
  filter_upwards [q.mass,h.words μ (original L)] with N e u
  have a := u 1
  simp only [shifted_original,one_smul,zero_depth,pow_zero,mul_one] at a
  rw [ownCost,packet_inserted]
  refine ⟨div_nonneg (seaCost_pos _ _ _) (norm_nonneg _),?_⟩
  have t := (tr.lattice i N).even
  rw [div_le_iff₀ (norm_pos_iff.mpr (same_nonzero t e.1 e.2 _)),mul_comm]
  exact seaCost_sup t (inserted_good D i N _) e.1 e.2 a _

#print axioms MassBridge.ownCost
#print axioms MassBridge.empty_cost
#print axioms MassBridge.placed_cost

end MassBridge
end
