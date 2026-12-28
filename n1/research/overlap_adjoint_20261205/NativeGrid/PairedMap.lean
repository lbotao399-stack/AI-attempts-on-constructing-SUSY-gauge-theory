import PairedBasis

/-!
# Matrix of the compressed map in the two paired bases
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {J : E → E} {S T : Submodule ℂ E} {m : ℕ}
variable (p : PairBasis J S m) (q : PairBasis J T m)

theorem expand_same (v : Fin (m*2) → ℂ) : ‖q.expand v‖ = ‖p.expand v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow,expand_norm,expand_norm]

theorem expand_column (i : Fin (m*2)) : p.v i ∈ S := by
  have h : p.v i ∈ LinearMap.range p.expand := ⟨Pi.single i 1,expand_single p i⟩
  rwa [expand_range] at h

def compressedMatrix (M : E →ₗ[ℂ] E) : Matrix (Fin (m*2)) (Fin (m*2)) ℂ :=
  fun i j => ⟪q.v i,M (p.v j)⟫_ℂ

theorem compressed_entry (M : E →ₗ[ℂ] E) (v : Fin (m*2) → ℂ) (i : Fin (m*2)) :
    (compressedMatrix p q M *ᵥ v) i = ⟪q.v i,M (p.expand v)⟫_ℂ := by
  rw [PairBasis.expand,Fintype.linearCombination_apply,map_sum,inner_sum,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_right,mul_comm,compressedMatrix]

theorem compressed_action (M : E →ₗ[ℂ] E) (h : ∀ x ∈ S, M x ∈ T) (v : Fin (m*2) → ℂ) :
    q.expand (compressedMatrix p q M *ᵥ v) = M (p.expand v) := by
  have e : M (p.expand v) ∈ LinearMap.range q.expand := by
    rw [expand_range]
    apply h
    have t : p.expand v ∈ LinearMap.range p.expand := LinearMap.mem_range_self _ _
    rwa [expand_range] at t
  obtain ⟨z,hz⟩ := e
  have a : compressedMatrix p q M *ᵥ v = z := by
    funext i
    rw [compressed_entry,←hz,expand_coeff]
  rw [a,hz]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.expand_same
#print axioms XuGap.MagneticGrid.expand_column
#print axioms XuGap.MagneticGrid.compressed_entry
#print axioms XuGap.MagneticGrid.compressed_action
