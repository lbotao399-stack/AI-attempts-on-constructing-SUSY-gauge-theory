import MassBridge.OwnCost

/-! At a fixed physical period any polynomial cost is met at logarithmic heat times. -/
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
variable {Y : ∀ N, Config (tr.size i N) → Obs (tr.size i N)}

theorem clock_bound (q : Window tr M) (h : Grows tr (ownCost tr i M Y)) (r : ℝ) :
    Grows tr (fun N => 1 + requirement (tr.β i N) (M N)
      (r*‖denominator (n:=tr.size i N) (tr.β i N) (M N)‖) (Y N)) := by
  have a := (pairs_grow tr i).mul q.inverse
  have b := (growth_const tr 10).add ((growth_const tr 14).mul (h.mul (growth_const tr r⁻¹)))
  have t := (growth_const tr 1).add (a.mul b)
  convert t using 1
  funext N
  simp only [requirement,ownCost,div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem timely (q : Window tr M) (h : Grows tr (ownCost tr i M Y))
    (hr : 0 < r) : ∀ᶠ l in atTop, ∀ᶠ N in atTop,
      Due (tr.β i N) (heatTime tr l N) (M N) r (Y N) := by
  obtain ⟨b,g⟩ := clock_bound q h r
  filter_upwards [eventually_ge_atTop b] with l e
  filter_upwards [g,q.mass,scale_ge tr 1] with N a m y
  rw [Due,heatTime,← Real.log_pow,referenceTime]
  have t := requirement_nn m.1
    (mul_pos hr (norm_pos_iff.mpr (same_nonzero (tr.lattice i N).even m.1 m.2 (tr.β i N))))
    (Y N) (tr.β i N)
  exact Real.log_le_log (by positivity) (((le_abs_self _).trans a).trans (pow_le_pow_right₀ y e))

theorem packet_times (q : Window tr M) (h : Powers D i M K)
    (μ : Fin 4) (W : Fin k → Word) (hr : 0 < r) :
    ∀ᶠ l in atTop, ∀ᶠ N in atTop,
      Due (tr.β i N) (heatTime tr l N) (M N) r (1 : Config (tr.size i N) → Obs (tr.size i N)) ∧
      ∀ x y, Due (tr.β i N) (heatTime tr l N) (M N) r (packets D i N μ W x y) := by
  have a : ∀ᶠ l in atTop, ∀ x y, ∀ᶠ N in atTop,
      Due (tr.β i N) (heatTime tr l N) (M N) r (packet D i N μ (W x) (W y)) :=
    eventually_all.mpr fun x => eventually_all.mpr fun y =>
      timely q (placed_cost q h μ (W x) (W y)) hr
  filter_upwards [a,timely q (empty_cost q i) hr] with l a' t
  filter_upwards [t,eventually_all.mpr (fun x => eventually_all.mpr (a' x))] with N e s
  exact ⟨e,s⟩

#print axioms MassBridge.clock_bound
#print axioms MassBridge.timely
#print axioms MassBridge.packet_times

end MassBridge
end
