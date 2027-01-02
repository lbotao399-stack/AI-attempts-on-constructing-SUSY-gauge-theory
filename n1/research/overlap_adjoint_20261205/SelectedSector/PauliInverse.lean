import XuGap.OriginalU11RawFluxFromActual851
import XuGap.ActualCommonRNMomentumRegister
import XuGap.ActualGeneratorWeak

/-! Primary physical momenta from the two measured first variations.
Use the source inverse of twice the Pauli matrix, before changing
to the lower translation frame. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}

def pauliInverse {Y : Type} [AddCommGroup Y] [Module ℂ Y] (M : Fin 2 → Fin 2 → Y) :
    Fin 4 → Y := ![(1/4:ℂ) • (M 0 0 + M 1 1), (1/4:ℂ) • (M 0 1 + M 1 0),
      (Complex.I/4:ℂ) • (M 0 1 - M 1 0), (1/4:ℂ) • (M 0 0 - M 1 1)]

theorem pauliInverse_exact (M : Fin 2 → Fin 2 → Module.End ℂ V) (i j : Fin 2) :
    M i j = (2:ℂ) • originalRawWordBispinor851 (pauliInverse M) i j := by
  fin_cases i <;> fin_cases j <;> simp [originalRawWordBispinor851,pauliInverse]
  all_goals match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem polar_diagonal {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (A B C D : V →ₗ[ℂ] Y) (h : ∀ w, ⟪A w,B w⟫_ℂ = ⟪C w,D w⟫_ℂ) (u v : V) :
    ⟪A u,B v⟫_ℂ = ⟪C u,D v⟫_ℂ := by
  have h₁ := h (u + v)
  have h₂ := h (u + Complex.I • v)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_I,h u,h v] at h₁ h₂
  have he : Complex.I * ⟪A u,B v⟫_ℂ = Complex.I * ⟪C u,D v⟫_ℂ := by
    linear_combination (Complex.I/2) * h₁ + (1/2:ℂ) * h₂
  exact mul_left_cancel₀ Complex.I_ne_zero he

theorem pauliInverse_pair {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (L : V →ₗ[ℂ] Y) (M : Fin 2 → Fin 2 → Module.End ℂ V) (u v : V) (j : Fin 4) :
    ⟪L u,L (pauliInverse M j v)⟫_ℂ =
      pauliInverse (fun i k => ⟪L u,L (M i k v)⟫_ℂ) j := by
  fin_cases j <;> simp [pauliInverse,inner_add_right,inner_sub_right,inner_smul_right,mul_add]

#print axioms XuGap.SelectedSector.pauliInverse
#print axioms XuGap.SelectedSector.pauliInverse_exact
#print axioms XuGap.SelectedSector.polar_diagonal
#print axioms XuGap.SelectedSector.pauliInverse_pair
end XuGap.SelectedSector
