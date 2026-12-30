import ParityRank.Approximate

/-! A small perturbation of either endpoint gives a trace-norm perturbation of the signal. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace ComplexOrder
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]
variable {F G : Matrix α ι ℂ} {K E : Matrix ι ι ℂ}
  {r : ℕ} {τ s w e : ℝ}

omit [DecidableEq ι] in
theorem trace_cost (P Y : Matrix α α ℂ) (hp : ‖P‖ ≤ 1) :
    ‖trace (P*Y)‖ ≤ Fintype.card α * ‖Y‖ := by
  rw [trace]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  rw [diag_apply,← VacuumRank.entry (P*Y) i i]
  refine (PiLp.norm_apply_le _ _).trans ((acting (P*Y) _).trans ?_)
  simpa using (Matrix.l2_opNorm_mul P Y).trans (mul_le_of_le_one_left (norm_nonneg _) hp)

omit [DecidableEq α] in
def small_rank (F : Matrix α ι ℂ) (r : ℕ) (τ : ℝ) : Prop :=
  ∃ W : Matrix α ι ℂ, W.rank ≤ r ∧ ‖F-W‖ ≤ τ

theorem small_row (ha : small_rank F r τ) (hb : ‖G‖ ≤ s) (hc : ‖K‖ ≤ w)
    (hp : Fintype.card α * (τ*w*s) ≤ e) : approximable (F*K*Gᴴ) r e := by
  obtain ⟨W,hr,ht⟩ := ha
  refine ⟨W*K*Gᴴ,(rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans hr),
    fun P hP => (trace_cost _ _ hP).trans ?_⟩
  rw [← Matrix.sub_mul,← Matrix.sub_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans hp
  have ht' : 0 ≤ τ := le_trans (norm_nonneg _) ht
  have hw : 0 ≤ w := le_trans (norm_nonneg _) hc
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ht hc (norm_nonneg _) ht')
  · rwa [Matrix.l2_opNorm_conjTranspose]

theorem small_column (ha : small_rank G r τ) (hb : ‖F‖ ≤ s) (hc : ‖K‖ ≤ w)
    (hp : Fintype.card α * (τ*w*s) ≤ e) : approximable (F*K*Gᴴ) r e := by
  obtain ⟨W,hr,ht⟩ := ha
  refine ⟨F*K*Wᴴ,(rank_mul_le_right _ _).trans (by rwa [rank_conjTranspose]),
    fun P hP => (trace_cost _ _ hP).trans ?_⟩
  rw [← Matrix.mul_sub,← conjTranspose_sub]
  rw [show τ*w*s = s*w*τ by ring] at hp
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans hp
  have hs : 0 ≤ s := le_trans (norm_nonneg _) hb
  have hw : 0 ≤ w := le_trans (norm_nonneg _) hc
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hb hc (norm_nonneg _) hs)
  · rwa [Matrix.l2_opNorm_conjTranspose]

#print axioms ParityRank.trace_cost
#print axioms ParityRank.small_rank
#print axioms ParityRank.small_row
#print axioms ParityRank.small_column

end ParityRank
end
