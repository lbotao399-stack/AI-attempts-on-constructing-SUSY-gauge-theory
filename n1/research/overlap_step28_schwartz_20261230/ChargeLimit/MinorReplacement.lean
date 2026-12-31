import ChargeLimit.MinorInsert
import ChargeLimit.MinorEnergy

/-! The replacement matrix is the direct sum, in the ambient
coordinates, of the compressed operator and a unitary pair. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

lemma spike_vec (p q : n) (z : ℂ) (v : n → ℂ) (i : n) :
    (spike p q z *ᵥ v) i = if i = p then z * v q else 0 := by
  by_cases h : i = p <;> simp [mulVec,dotProduct,spike,h]

lemma twin_vec (p q : n) (v : n → ℂ) (i : n) :
    (twin p q *ᵥ v) i = (if i = p then v q else 0) + (if i = q then -v p else 0) := by
  rw [twin,Matrix.add_mulVec,Pi.add_apply,spike_vec,spike_vec,one_mul,neg_one_mul]

lemma replace_energy {p q : n} (hne : p ≠ q) (A : Matrix n n ℂ) (v : n → ℂ) :
    energy (replacePair p q A *ᵥ v) =
      energy (compress p (compress q A) *ᵥ v) + ‖v q‖^2 + ‖v p‖^2 := by
  let y := compress p (compress q A) *ᵥ v
  have hp : y p = 0 := by
    unfold y
    rw [compress_eval,drop_apply,if_pos rfl]
  have hq : y q = 0 := by
    unfold y
    rw [compress_eval,drop_apply,if_neg hne.symm,compress_eval,drop_apply,if_pos rfl]
  have hp' : ‖v q‖^2 = ∑ i, if i = p then ‖v q‖^2 else 0 := by simp
  have hq' : ‖v p‖^2 = ∑ i, if i = q then ‖v p‖^2 else 0 := by simp
  rw [replacePair,Matrix.add_mulVec,hp',hq',energy,energy,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply,twin_vec]
  change ‖y i + _‖^2 = ‖y i‖^2 + _ + _
  by_cases hi : i = p
  · simp [hi,hp,hne]
  by_cases hj : i = q
  · simp [hj,hq,hne.symm]
  simp [hi,hj]

theorem replace_bound {p q : n} (hne : p ≠ q) {A : Matrix n n ℂ} (h : ‖A‖ ≤ 1) :
    ‖replacePair p q A‖ ≤ 1 := by
  rw [energy_iff] at h ⊢
  intro v
  rw [replace_energy hne,compress_eval,compress_eval]
  have hb := (drop_bound p _).trans ((drop_bound q _).trans (h (drop q *ᵥ (drop p *ᵥ v))))
  have hd := drop_energy q (drop p *ᵥ v)
  rw [drop_apply,if_neg hne.symm] at hd
  exact (add_le_add_left (add_le_add_left hb _ |>.trans_eq hd) _).trans_eq (drop_energy p v)

end ChargeLimit.Minor
