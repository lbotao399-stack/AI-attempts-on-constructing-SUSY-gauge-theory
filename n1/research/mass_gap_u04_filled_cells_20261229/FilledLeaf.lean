import XuGap.FilledLeafSources
import XuGap.FilledLeafCount

/-!
# From the marked local estimates to B6 in the lattice DAG

The onset in N is uniform over all filled words at that period.
The input uses the given wall convention and the literal massless
trajectory. The two output types are the upstream definitions.
-/

noncomputable section
open LatticeGap GoT Filter LatticeDag.BoundsSplit
namespace XuGap.Filled

variable {tr : Trajectory} (D : Notes tr) (u : ℕ → ℕ → ℝ)

def CellSources : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ),
    (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ →
    ∃ (r : ℕ) (S : Scale) (B : Data) (P : Plan S B), k ≤ B.k ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) →
    ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w → LocalExpansion D u P i H N w

theorem cell_numerator (h : CellSources D u) : FilledNumerator D u := by
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r,S,B,P,hk,hp⟩ := h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨P.base,r,?_⟩
  filter_upwards [hp] with i hi H hH
  filter_upwards [hi H hH,eventually_ge_atTop B.t] with N hn ht w hw
  rw [word_integral]
  have hc := (filled_count hw).trans (Nat.mul_le_mul_right _ hk)
  exact undivided _ _ _ _ _ _ P _ _ ht hc
    (local_representation D u P i H N w (hn w hw))

theorem cell_bound (hv : VacuumLower (tr := tr) u)
    (h : CellSources D u) : FilledCells D :=
  filledCells hv (cell_numerator D u h)

#print axioms XuGap.Filled.CellSources
#print axioms XuGap.Filled.cell_numerator
#print axioms XuGap.Filled.cell_bound

end XuGap.Filled
