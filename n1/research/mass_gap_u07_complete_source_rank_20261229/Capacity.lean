import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite spectral capacity. The Pfaffian input is its square identity.
Only the packing matrix and the output rank enter the dimension bounds. -/

namespace VacuumRank

open Module
variable {ι : Type} [Fintype ι] {k : ℕ}

/-- A low pair matrix factors through the actual fine projection.
An arbitrary right factor is enough. No commutation with an observer. -/
theorem low_capacity
    (L : Matrix (Fin (2*k)) ι ℂ) (E : Matrix ι ι ℂ)
    (R : Matrix ι (Fin (2*k)) ℂ) (w : ℂ)
    (hid : w ^ 2 = (L * E * R).det) (hw : w ≠ 0) :
    2*k ≤ E.rank := by
  have h : IsUnit (L * E * R) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [hid.symm]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hw))
  calc
    2*k = (L * E * R).rank := by rw [Matrix.rank_of_isUnit _ h, Fintype.card_fin]
    _ ≤ (L * E).rank := Matrix.rank_mul_le_left _ _
    _ ≤ E.rank := Matrix.rank_mul_le_right _ _

/-- Any detector with finite-dimensional range misses at least the
excess in the actual image of E, even if chosen after seeing E. -/
theorem misses {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (E : Matrix ι ι ℂ) (Q : (ι → ℂ) →ₗ[ℂ] Y) {r j : ℕ}
    (hr : finrank ℂ (LinearMap.range Q) ≤ r) (he : r + j ≤ E.rank) :
    j ≤ finrank ℂ (LinearMap.range E.mulVecLin ⊓ LinearMap.ker Q :
      Submodule ℂ (ι → ℂ)) := by
  let U := LinearMap.range E.mulVecLin
  let B := Q.comp U.subtype
  have hB : finrank ℂ (LinearMap.range B) ≤ r :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range U.subtype Q)).trans hr
  have hk : Submodule.map U.subtype (LinearMap.ker B) ≤ U ⊓ LinearMap.ker Q := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  refine le_trans ?_ (Submodule.finrank_mono hk)
  rw [Submodule.finrank_map_subtype_eq]
  have hsum : finrank ℂ (LinearMap.range B) + finrank ℂ (LinearMap.ker B) = E.rank :=
    B.finrank_range_add_finrank_ker
  omega

/-- A split detector may discard some directions. All discarded
dimensions must still be counted when bounding its capacity. -/
theorem split_budget {r j u s : ℕ} (ht : 2*k ≤ u + s)
    (hr : s < r + j) : 2*k + 1 ≤ r + j + u := by omega

end VacuumRank

#print axioms VacuumRank.low_capacity
#print axioms VacuumRank.misses
#print axioms VacuumRank.split_budget
