import MassBridge.ActualLimit

/-! The residual schedule m = a ρ with a ≤ ρ² satisfies the direct lower power bound while violating every polynomial price for comparison to zero. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}

def Residual (tr : Trajectory) (i : ℕ) : Prop :=
  ∀ᶠ N in atTop, ∃ ρ : ℝ, 0 ≤ ρ ∧ tr.m i N = tr.a N * ρ ∧ tr.a N ≤ ρ^2

theorem Residual.square (r : Residual tr i) : ∀ᶠ N in atTop, tr.a N^2 ≤ tr.m i N := by
  filter_upwards [r,fine tr] with N h a
  obtain ⟨ρ,p,e,q⟩ := h
  have u := tr.a_pos N
  have b : tr.a N ≤ ρ := by
    by_contra! t
    nlinarith [mul_le_mul_of_nonneg_left a u.le]
  rw [e,pow_two]
  exact mul_le_mul_of_nonneg_left b u.le

theorem Residual.floor (r : Residual tr i) : Floor tr i :=
  ⟨2,r.square⟩

theorem Residual.fast (r : Residual tr i) (k : ℕ) :
    ∀ᶠ N in atTop, scale tr N ^ k * partitionSize tr i N 0 <
      partitionSize tr i N (tr.m i N) := by
  filter_upwards [r,r.floor.band,SeaDisk.physical_fast tr i k] with N h b g
  obtain ⟨ρ,p,e,q⟩ := h
  rw [e] at b ⊢
  exact g ρ p b.2.le q

theorem Residual.unpriced (r : Residual tr i) : ¬ SeaDisk.Priced tr i (tr.m i) := by
  rintro ⟨k,u⟩
  obtain ⟨N,a,b⟩ := (u.and (r.fast k)).exists
  exact not_lt_of_ge ((div_le_iff₀ (sharp_pos tr i N)).mp ((le_abs_self _).trans a)) b

theorem Residual.no_reference (r : Residual tr i) : ¬ Reference tr i (tr.m i) :=
  fun h => r.unpriced h.partition

#print axioms MassBridge.Residual
#print axioms MassBridge.Residual.square
#print axioms MassBridge.Residual.floor
#print axioms MassBridge.Residual.fast
#print axioms MassBridge.Residual.unpriced
#print axioms MassBridge.Residual.no_reference

end MassBridge
end
