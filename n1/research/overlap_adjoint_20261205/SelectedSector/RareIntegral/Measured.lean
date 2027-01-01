import RareIntegral.Allowance

/-! Only pointwise measurability of the fixed coefficient and the moving observations is used. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    {x : E} {S : Set (I → ℝ)}
    (m : Form) (ok : Prop) (z : S → ℂ) (W : S → E → ℂ) (Z : S → E → Fin k → Fin 3 → ℝ)
    (mz : Measurable z) (mw : ∀ w, Measurable (fun y => W y w))
    (mv : ∀ w j, Measurable (fun y => Z y w j))
    (hr : 0 < R) (ha : 0 ≤ A) (hd : 0 ≤ D) (hl : 0 ≤ L) (hb : 0 ≤ B)
    (cap : ∀ y, m = .exponent → ‖z y‖ ≤ B)
    (p : ∀ᶠ w in 𝓝 x, ∀ y j, HeldChart.speed N w A D (fun r => Z y r j))
    (q : ∀ᶠ w in 𝓝 x, ∀ y, priced N w L 1 (W y))

omit [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include mz mw mv in
theorem measurable (R : ℝ) (b : Choice k) (w : E) :
    Measurable (fun y => branch m ok R (z y) (W y w) (Z y w) b) := by
  have hi : Measurable (fun y => interior R (Z y w)) :=
    Finset.measurable_prod _ (fun j _ => (smooth_inner _).continuous.measurable.comp (mv w j))
  have he (i : Fin k) : Measurable (fun y => piece R (Z y w) i) :=
    (measurable_const.sub ((smooth_rare _).continuous.measurable.comp (mv w i))).mul
      (Finset.measurable_prod _ (fun j _ => (smooth_rare _).continuous.measurable.comp (mv w j)))
  have pr : Measurable (fun y => principal R (z y) (W y w) (Z y w)) :=
    ProtectedIntegral.measured .exponent mz ((mw w).mul (Complex.continuous_ofReal.measurable.comp hi))
  by_cases h : ok ∧ m = .exponent
  · rcases b with _|(_|i) <;> simp only [branch,if_pos h]
    · exact measurable_const
    · exact pr
    exact ((ProtectedIntegral.measured .exponent mz (mw w)).sub pr).mul
      (Complex.continuous_ofReal.measurable.comp (he i))
  cases b <;> simp only [branch,if_neg h]
  · exact ProtectedIntegral.measured m mz (mw w)
  exact measurable_const

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.measurable
