import Paper.Free

/-! # The spatial block at the identity field

Use the actual antiperiodic translations of Step 2. No simultaneous
diagonalization is necessary. A strict estimate on each spatial
direction survives any injective compression to a spin block. -/

namespace Paper.Entry
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

/-- The signed free shift has no invariant vector. -/
theorem spatial_direction (cut : Lattice N) (i : Fin 4) :
    (1 - (1/2:ℝ) • (hopping cut (trivialField N) i +
      star (hopping cut (trivialField N) i))).PosDef := by
  let T := hopping cut (trivialField N) i
  have p : Function.Injective (1 - T).mulVec := by
    change Function.Injective (1 - T).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro v h
    rw [mulVecLin_apply,sub_mulVec,one_mulVec,sub_eq_zero] at h
    exact no_constant cut i v h.symm
  have e : 1 - (1/2:ℝ) • (T + star T) = (1/2:ℝ) • ((1-T)ᴴ * (1-T)) := by
    have r : star T * T = 1 := (hop_unitary cut _ i).1
    rw [← star_eq_conjTranspose,star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,r]
    module
  rw [e]
  exact (PosDef.conjTranspose_mul_self _ p).smul (by norm_num : (0:ℝ) < 1/2)

theorem spatial_block (cut : Lattice N) {α : Type} [Fintype α] [DecidableEq α]
    (F : Matrix (Component N) α ℂ) (r : Function.Injective F.mulVec) :
    IsUnit (Fᴴ * (∑ i : Fin 3, (1 - (1/2:ℝ) • (hopping cut (trivialField N) i.castSucc +
      star (hopping cut (trivialField N) i.castSucc)))) * F) := by
  apply Matrix.PosDef.isUnit
  apply Matrix.PosDef.conjTranspose_mul_mul_same _ r
  exact Matrix.posDef_sum Finset.univ_nonempty (fun i _ => spatial_direction cut i.castSucc)

end
end Paper.Entry
