import BoundaryWords.ScalarGrowth

/-! Every fixed ordered field admits a cutoff power times a finite sample bound. Neither the power nor the sampled derivatives depend on the test function. -/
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
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}
variable {f g : ℕ → ℝ} {i N : ℕ}
variable {M : ℕ → ℝ}
open LatticeDag.BoundsSplit PairedWords
variable {D : Notes tr} {z : Constants}
open GoT
variable {τ : ℝ} {T : Finset (List (Fin 4))} {μ : Fin 4} {w : Word}

def ResponseSize (D : Notes tr) (i : ℕ) (M : ℕ → ℝ) (V : Label) (k : ℕ) : Prop :=
  ∃ s : Finset (List (Fin 4)), ∀ᶠ N in atTop, ∀ (φ : Test) (τ : ℝ), 0 ≤ τ →
    Sample tr i N s φ τ → ∀ U,
      weighted (M N) (atMark D i N V φ U) ≤ scale tr N ^ k * τ

theorem field_power (q : Reference tr i M) (p : NumberData D z)
    (h : ScalarPowers tr z i) (V : Label) : ∃ k, ResponseSize D i M V k := by
  classical
  obtain ⟨r,e⟩ := LatticeDag.OneMap.exists_dim V
  obtain ⟨T,b,g⟩ := scalar_growth h V
  have f : Grows tr (fieldCap D.R i V r M) := field_growth (tr:=massless tr) (i:=i) (M:=M)
    ⟨q.mass,q.inverse,q.partition⟩ D.R e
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

#print axioms BoundaryWords.ResponseSize
#print axioms BoundaryWords.field_power

end BoundaryWords
end
