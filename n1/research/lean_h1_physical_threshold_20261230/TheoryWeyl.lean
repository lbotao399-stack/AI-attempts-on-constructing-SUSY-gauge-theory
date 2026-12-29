import TheoryCanonical
import TheorySequence
import TheoryResidual

/-!
# Orthonormal approximate energy eigenvectors for the original theory

This does not assert that any mass shell carries nonzero spectral measure.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem weyl (h : SYM T) :
    ∃ v : ℕ → T.U.smooth, Orthonormal ℂ (fun n => (v n : T.H)) ∧
      (∀ n, ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0) ∧
      Tendsto (fun n => ‖(T.U.P 0 (v n) : T.H) - (threshold T : ℂ) • (v n : T.H)‖)
        atTop (𝓝 0) := by
  obtain ⟨M⟩ := model_exists h
  rw [threshold_eq h M]
  obtain ⟨d, a, v, lim, bands, sep⟩ := shells h M
  have unit (n) : ‖(v n : T.H)‖ = 1 := (bands n).2.2.1
  have exc (n) : ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0 :=
    away M ((edge_pos h M).trans (bands n).1).le (bands n).2.2.2.1
  have disj (i j : ℕ) (lt : i < j) : ⟪(v i : T.H), (v j : T.H)⟫_ℂ = 0 :=
    shell_ortho M.toBase (sep i j lt) (bands i).2.2.2.1 (bands j).2.2.2.2
  refine ⟨v, ⟨unit, ?_⟩, exc, ?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with ij | ji
    · exact disj i j ij
    change ⟪(v i : T.H), (v j : T.H)⟫_ℂ = 0
    rw [← inner_conj_symm, disj j i ji, map_zero]
  have top := (lim.pow 2).sub_const (edge M ^ 2)
  rw [sub_self] at top
  have small := squeeze_zero (fun n => sq_nonneg _)
    (fun n => residual h M ((bands n).1.trans (bands n).2.1) (v n) (exc n)
      (unit n) (bands n).2.2.2.2) top
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using small.sqrt

#print axioms GoT.Physical.weyl
end GoT.Physical
