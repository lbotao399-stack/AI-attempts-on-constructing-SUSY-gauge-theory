import XuGap.FilledNumerator

/-!
# Uniform quantifiers for the filled-cell application

The same choice works for every period. The onset of the
representation at a fixed period is allowed to depend on the
tests, fields, shape of the observation and that period.
-/

noncomputable section
open LatticeGap GoT Filter
namespace XuGap.Filled

variable {S : Scale} {B : Data}

theorem volume_power {tr : Trajectory} (R : Renormalization tr)
    (P : Plan S B) (i side : ℕ) {k : ℕ}
    (V : Fin k → Label) (f : Fin k → Test) (c : ℕ → Fin k → ℂ) (u : ℕ → ℝ)
    (hk : k ≤ B.k * side ^ 4)
    (h : ∀ᶠ N in atTop, Representation R i N V f (c N) P (side ^ 4) (u N)) :
    ∀ᶠ N in atTop, Real.exp (-u N) * ‖numerator R i N V f (c N)‖ ≤ P.base ^ (side ^ 4) := by
  filter_upwards [h,eventually_ge_atTop B.t] with N hn ht
  exact scaled R i N V f (c N) P _ (u N) ht hk hn

/-- The base and all auxiliary choices are made before the
trajectory, number of cells, fields, cutoffs and scalar shifts. -/
theorem uniform (S : Scale) (B : Data) :
    ∃ P : Plan S B, 0 < P.base ∧
      ∀ {tr : Trajectory} (R : Renormalization tr) (i side : ℕ) (k : ℕ)
        (V : Fin k → Label) (f : Fin k → Test) (c : ℕ → Fin k → ℂ) (u : ℕ → ℝ),
        k ≤ B.k * side ^ 4 →
        (∀ᶠ N in atTop, Representation R i N V f (c N) P (side ^ 4) (u N)) →
        ∀ᶠ N in atTop,
          Real.exp (-u N) * ‖numerator R i N V f (c N)‖ ≤ P.base ^ (side ^ 4) := by
  obtain ⟨P⟩ := S.plan B
  exact ⟨P,P.base_pos,fun R i side _ V f c u => volume_power R P i side V f c u⟩

#print axioms XuGap.Filled.volume_power
#print axioms XuGap.Filled.uniform

end XuGap.Filled
