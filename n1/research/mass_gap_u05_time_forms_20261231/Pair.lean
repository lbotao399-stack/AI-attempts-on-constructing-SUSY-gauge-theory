import TimeForms.Uniform

/-! The Hermitian cone bounds a mixed entry by the arithmetic mean of the two diagonals. -/
noncomputable section
namespace TimeForms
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}

theorem gram_pos {A : Fin 2 → Fin 2 → ℂ} (h : Gram A) (z : Fin 2 → ℂ) :
    0 ≤ (quadratic z A).re := by
  obtain ⟨t,a,b⟩ := h z
  rw [b,Complex.ofReal_re]
  exact a

theorem pair_identity {A : Fin 2 → Fin 2 → ℂ} (h : Gram A) :
    quadratic ![A 0 1,-(‖A 0 1‖:ℂ)] A =
    (‖A 0 1‖:ℂ)^2 * (A 0 0 + A 1 1 - 2 * (‖A 0 1‖:ℂ)) := by
  have t : star (A 0 1) * A 0 1 = (‖A 0 1‖:ℂ)^2 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp only [quadratic,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    star_neg,show star (‖A 0 1‖:ℂ) = (‖A 0 1‖:ℂ) by simp,← gram_hermitian h 1 0]
  linear_combination (A 0 0 - 2 * (‖A 0 1‖:ℂ)) * t

theorem pair_norm {A : Fin 2 → Fin 2 → ℂ} (h : Gram A)
    (a : (A 0 0).re ≤ M) (b : (A 1 1).re ≤ M) : ‖A 0 1‖ ≤ M := by
  by_cases e : A 0 1 = 0
  · have t := gram_pos h ![1,0]
    simp [quadratic,Fin.sum_univ_two] at t
    rw [e,norm_zero]
    exact t.trans a
  have u := gram_pos h ![A 0 1,-(‖A 0 1‖:ℂ)]
  rw [pair_identity h,← Complex.ofReal_pow,Complex.re_ofReal_mul] at u
  have p := nonneg_of_mul_nonneg_right u (sq_pos_of_pos (norm_pos_iff.mpr e))
  simp at p
  linarith

#print axioms TimeForms.gram_pos
#print axioms TimeForms.pair_identity
#print axioms TimeForms.pair_norm

end TimeForms
end
