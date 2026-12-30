import LoFlow

/-!
# Strong continuity suffices for the mixed error term
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory}

theorem boost_zero : boost 0 = 1 := by
  have e := boost_add 0 0
  rw [zero_add] at e
  exact mul_left_cancel ((e.symm).trans (mul_one _).symm)

theorem boost_cont : Continuous boost := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem small_change (q : T.H) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ z : ℂ in 𝓝 0, ‖T.U.lor (boost (-z.im)) q - q‖ ≤ ε/3 := by
  have c : Continuous (fun z : ℂ => T.U.lor (boost (-z.im)) q) :=
    (T.U.lor_continuous q).comp (boost_cont.comp Complex.continuous_im.neg)
  have e : Tendsto (fun z : ℂ => T.U.lor (boost (-z.im)) q) (𝓝 0) (𝓝 q) := by
    simpa [boost_zero] using c.tendsto 0
  exact (tendsto_iff_norm_sub_tendsto_zero.mp e).eventually_le_const (by positivity)

#print axioms LorentzFirst.boost_zero
#print axioms LorentzFirst.boost_cont
#print axioms LorentzFirst.small_change
end LorentzFirst
