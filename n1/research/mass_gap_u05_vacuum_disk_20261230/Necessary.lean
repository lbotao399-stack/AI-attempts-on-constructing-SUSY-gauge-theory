import SeaDisk.FastRatio

/-! Every admissible polynomial reference must lie below a power arbitrarily close to quadratic. The physical slow-mass path cannot itself serve as that reference. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {x y : Site n}
open XuGap.OriginalMeasure LatticeGap MeasureTheory
variable {tr : Trajectory} {i N k : ℕ} {s : ℝ}
open scoped ComplexOrder
open XuGap.ActualU2GaugeMass
variable {M S : ℕ → ℝ} {ε C : ℝ}

def Priced (tr : Trajectory) (i : ℕ) (M : ℕ → ℝ) :=
  Grows tr (fun N => partitionSize tr i N (M N) / partitionSize tr i N 0)

theorem Priced.small (h : Priced tr i M) (p : ∀ᶠ N in atTop, 0 < M N ∧ M N ≤ 1)
    (e : 0 < ε) : ∀ᶠ N in atTop, M N < tr.a N ^ (2-ε) := by
  obtain ⟨k,t⟩ := h
  filter_upwards [p,t,fast_power tr i k e] with N a b g
  by_contra! q
  exact not_lt_of_ge ((div_le_iff₀ (sharp_pos tr i N)).mp ((le_abs_self _).trans b))
    (g _ a.1 a.2 q)

theorem reference_small (h : Reference tr i M) (e : 0 < ε) :
    ∀ᶠ N in atTop, M N < tr.a N ^ (2-ε) :=
  Priced.small (show Priced tr i M from h.partition) h.mass e

theorem physical_forbidden (h : ∀ᶠ N in atTop,
    0 ≤ M N ∧ tr.a N * M N ≤ 1 ∧ tr.a N ≤ (M N)^2) :
    ¬ Priced tr i (fun N => tr.a N * M N) := by
  rintro ⟨k,t⟩
  obtain ⟨N,⟨p,b,q⟩,y,g⟩ := (h.and (t.and (physical_fast tr i k))).exists
  exact not_lt_of_ge ((div_le_iff₀ (sharp_pos tr i N)).mp ((le_abs_self _).trans y))
    (g _ p b q)

#print axioms SeaDisk.Priced
#print axioms SeaDisk.Priced.small
#print axioms SeaDisk.reference_small
#print axioms SeaDisk.physical_forbidden

end SeaDisk
end
