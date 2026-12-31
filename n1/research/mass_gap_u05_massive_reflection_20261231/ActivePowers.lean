import MassBridge.Profile

/-! Polynomially bounded ordered fields at the positive sea, including subtractions. -/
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

theorem active_power (q : Window tr M) (p : NumberData D z)
    (h : ScalarPowers tr z i) (V : Label) : ∃ k, ResponseSize D i M V k := by
  classical
  obtain ⟨r,e⟩ := LatticeDag.OneMap.exists_dim V
  obtain ⟨T,b,g⟩ := scalar_growth h V
  have f : Grows tr (fieldCap D.R i V r M) := profile (tr:=massless tr) i (M:=M)
    ⟨q.mass,q.inverse⟩ D.R e
  obtain ⟨k,hk⟩ := (growth_const tr (tr.side i ^ 4)).mul (f.add g)
  refine ⟨k,derivatives r ∪ T,?_⟩
  filter_upwards [b,q.mass,hk] with N zN hN a φ τ t s U
  have y : Sample tr i N T φ τ :=
    fun γ j => s γ (Finset.mem_union_right _ j)
  have x : Sample tr i N (derivatives r) φ τ :=
    fun γ j => s γ (Finset.mem_union_left _ j)
  rw [atMark,p.scalar]
  apply (weighted_sub _ _ _).trans
  change weighted (M N) (order (D.R.smear i N V φ U)) +
    weighted (M N) (algebraMap ℂ (Obs (tr.size i N)) (averagedNumber tr i N (z i N V) φ)) ≤ _
  rw [weighted_const]
  apply (add_le_add (bound_smear D.R e hN.1 hN.2 U x t) (bound_scalar zN y)).trans
  calc
    _ = tr.side i ^ 4 * (fieldCap D.R i V r M N + scalarCap T z i V N) * τ := by
      change tr.side i ^ 4 * (τ * fieldCap D.R i V r M N) + _ = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans a) t


theorem active_powers (q : Window tr M) (p : NumberData D z)
    (h : ScalarPowers tr z i) : ∃ K, Powers D i M K := by
  choose K g using active_power q p h
  exact ⟨K,g⟩

#print axioms MassBridge.active_power
#print axioms MassBridge.active_powers

end MassBridge
end
