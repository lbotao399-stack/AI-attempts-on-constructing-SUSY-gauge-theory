import BoundaryWords.UniformSamples

/-! An order for each label works for iterated differences of arbitrary depth and offset. It is fixed before the power of the desired error is chosen. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}

def Powers (D : Notes tr) (i : ℕ) (M : ℕ → ℝ) (K : Label → ℕ) : Prop :=
  ∀ V, ResponseSize D i M V (K V)

theorem powers_of (q : Reference tr i M) (p : NumberData D z)
    (h : ScalarPowers tr z i) : ∃ K, Powers D i M K := by
  choose K g using field_power q p h
  exact ⟨K,g⟩

theorem Powers.differences (h : Powers D i M K) (μ : Fin 4)
    (V : Label) (φ : Test) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ (v : E4) U,
      weighted (M N) (atMark D i N V
        (shiftT v (diffTest (PairedWords.delta tr μ N) φ k)) U) ≤
      scale tr N ^ (K V + 1) * (tr.a N)^k := by
  obtain ⟨T,g⟩ := h V
  filter_upwards [g,sample_differences tr i μ φ k T] with N a s v U
  rw [pow_succ,mul_assoc]
  exact a _ _ (mul_nonneg (scale_pos tr _).le (pow_nonneg (tr.a_pos _).le _)) (s v) U

#print axioms BoundaryWords.Powers
#print axioms BoundaryWords.powers_of
#print axioms BoundaryWords.Powers.differences

end BoundaryWords
end
