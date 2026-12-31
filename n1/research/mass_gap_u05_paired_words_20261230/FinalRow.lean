import PairedWords.Descend

/-! The same physical insertion acts at the retained level on both histories. Only the subsequent substitution maps may change. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
variable {M ε : ℝ} {t N : ℕ} {u : ℕ → ℕ → ℝ}

def atRetained (T : Substitutions E) (V : E 0 →L[ℂ] ℂ) (B : Column (E t)) :
    E t →L[ℂ] ℂ :=
  V.comp ((descend T t).comp B)

theorem row_change {T S : Substitutions E} {V : E 0 →L[ℂ] ℂ} {B : Column (E t)}
    (hT : Within 1 (M * ε) (descend T t) (descend S t))
    (hv : ‖V‖ ≤ 1) (hb : ‖B‖ ≤ M) (hM : 1 ≤ M) :
    Within (M^2) (M^2 * ε) (atRetained T V B) (atRetained S V B) := by
  have h := (Within.same hv).comp (hT.comp (Within.same hb))
  simp only [one_mul,zero_mul,add_zero,zero_add] at h
  rw [mul_right_comm M ε M,← pow_two] at h
  exact h.weaken (by nlinarith) le_rfl

theorem step_rows {T S : Substitutions E} {V : E 0 →L[ℂ] ℂ} {B : Column (E t)}
    {b : ℕ → ℝ} (h : Feedback u) (ht : t ≤ N)
    (hc : ∀ j < t, 0 ≤ b j) (hs : ∑ j ∈ Finset.range t, b j ≤ M)
    (hT : ∀ j < t, Within 1 (b j * u (j+1) N) (T j) (S j))
    (hv : ‖V‖ ≤ 1) (hb : ‖B‖ ≤ M) (hM : 1 ≤ M) :
    Within (M^2) (M^2 * allowance t N) (atRetained T V B) (atRetained S V B) := by
  apply row_change _ hv hb hM
  exact (down_bound (r := fun j => b j * u (j+1) N) hT).weaken le_rfl
    (price_sum h ht hc hs (fun _ _ => le_rfl))

#print axioms PairedWords.atRetained
#print axioms PairedWords.row_change
#print axioms PairedWords.step_rows

end PairedWords
end
