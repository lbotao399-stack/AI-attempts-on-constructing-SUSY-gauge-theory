import LatticeSymm.Generators
import LatticeDag.Split.Charges.Improve

/-! Convert the two vector-spinor indices of a current into one ordinary
axis. The lattice time direction 3 corresponds to Euclidean component 0. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory
open scoped Matrix

namespace LatticeSymm

variable {L : Type} [AddCommGroup L] [Module ℂ L]

theorem unpack (A B : Matrix (Fin 2) (Fin 2) ℂ) (J : Fin 4 → Fin 2 → L) (γ i j : Fin 2) :
    (∑ c, ∑ d, ∑ α, (A i c * B j d * A γ α) • ∑ μ, tm μ c d • J μ α) =
      ∑ μ, (A * tm μ * Bᵀ) i j • ∑ α, A γ α • J μ α := by
  have aux (c d : Fin 2) :
      (∑ α, (A i c * B j d * A γ α) • ∑ μ, tm μ c d • J μ α) =
      ∑ μ, (A i c * tm μ c d * B j d) • ∑ α, A γ α • J μ α := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by congr 1; ring
  simp_rw [aux]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext d
    rw [Finset.sum_comm]
  exact Finset.sum_comm

/-- The same component test after reindexing by the lattice convention. -/
theorem lattice_components {X Y : Fin 4 → L}
    (h : ∀ i j, ∑ ν, tm (ν + 1) i j • X ν = ∑ ν, tm (ν + 1) i j • Y ν) (ν) : X ν = Y ν := by
  have e : ∀ i j, ∑ μ, tm μ i j • X (μ - 1) = ∑ μ, tm μ i j • Y (μ - 1) := by
    intro i j
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 4)), ← Equiv.sum_comp (Equiv.addRight (1 : Fin 4))
      (fun μ => tm μ i j • Y (μ - 1))]
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using h i j
  simpa only [add_sub_cancel_right] using WardLabels.comp_eq e (ν + 1)

end LatticeSymm

#print axioms LatticeSymm.unpack
#print axioms LatticeSymm.lattice_components
