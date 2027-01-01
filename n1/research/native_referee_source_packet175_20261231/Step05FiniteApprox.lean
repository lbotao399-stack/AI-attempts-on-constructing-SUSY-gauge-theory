import Step18DelayedReflection

/-!
The finite-cutoff conclusion of Step05, as distinct from the limiting
positivity receiver of Step18. The actual physical/auxiliary normalized
entry bounds and the auxiliary thermal Gram must be supplied by the
actual same-period mass-fit/marked-source proof.
-/
namespace Paper
open Matrix Complex Filter
open scoped Topology
noncomputable section

/-- A finite reflected quadratic form has a vanishing negative part
under the actual delayed auxiliary comparison. No convergence of the
physical correlation entries is assumed here. -/
theorem step05_finite_negative_part {m : ℕ}
    (G : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (A : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (r : ℕ → ℝ) (ε : ℕ → Fin m → Fin m → ℕ → ℝ)
    (small : Tendsto r atTop (𝓝 0))
    (he : ∀ t i j, Tendsto (ε t i j) atTop (𝓝 0))
    (err : ∀ t i j, ∀ᶠ n in atTop, ‖G n i j - A t n i j‖ ≤ r t + ε t i j n)
    (aux : ∀ t n, ReflectedGramPositive (A t n))
    (v : Fin m → ℂ) :
    Tendsto (fun n => max 0 (-(reflectedGramEval (G n) v).re)) atTop (𝓝 0) := by
  obtain ⟨d,hd,ed⟩ := delayed_error_eventual G A r ε small he err
  let C := reflectedErrorCost v
  have hdC : Tendsto (fun t => d t * C) atTop (𝓝 0) := by
    simpa using hd.mul_const C
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => lt_of_lt_of_le hb (le_max_left _ _)
  · intro b hb
    obtain ⟨t,ht⟩ := (hdC.eventually (gt_mem_nhds hb)).exists
    have h := eventually_all.mpr (fun i => eventually_all.mpr (fun j => ed t i j))
    filter_upwards [h] with n hn
    have q := reflectedGramEval_error (G n) (A t n) v (d t) hn
    have a := (Complex.abs_re_le_norm (reflectedGramEval (G n) v -
      reflectedGramEval (A t n) v)).trans q
    rw [Complex.sub_re] at a
    have a' := (abs_le.mp a).1
    have hp := (aux t n v).1
    have hn' : -(reflectedGramEval (G n) v).re ≤ d t * C := by
      dsimp [C]
      linarith
    exact max_lt_iff.mpr ⟨hb,lt_of_le_of_lt hn' ht⟩

/-- Actual literal fixed-period lattice Gram version, no cut-limit premise.
The word list is exactly the physical finite reflected source list. -/
theorem actual_literal_step05_finite_error {m : ℕ}
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ)
    (terms : Fin m → Fin m → List LiteralGramTerm)
    (A : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (r : ℕ → ℝ) (ε : ℕ → Fin m → Fin m → ℕ → ℝ)
    (small : Tendsto r atTop (𝓝 0))
    (he : ∀ t i j, Tendsto (ε t i j) atTop (𝓝 0))
    (err : ∀ t i j, ∀ᶠ n in atTop,
      ‖literalGramRead (N n) (a n) (β n) c (Z n) (terms i j) - A t n i j‖ ≤ r t + ε t i j n)
    (aux : ∀ t n, ReflectedGramPositive (A t n))
    (v : Fin m → ℂ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n,
      0 ≤ δ n ∧ -δ n ≤
        (reflectedGramEval (fun i j => literalGramRead (N n) (a n) (β n) c (Z n) (terms i j)) v).re := by
  let G : ℕ → Matrix (Fin m) (Fin m) ℂ :=
    fun n i j => literalGramRead (N n) (a n) (β n) c (Z n) (terms i j)
  refine ⟨fun n => max 0 (-(reflectedGramEval (G n) v).re),
    step05_finite_negative_part G A r ε small he err aux v, ?_⟩
  intro n
  refine ⟨le_max_left _ _, ?_⟩
  have h := le_max_right 0 (-(reflectedGramEval (G n) v).re)
  change -(max 0 (-(reflectedGramEval (G n) v).re)) ≤ (reflectedGramEval (G n) v).re
  linarith

end
end Paper
#print axioms Paper.step05_finite_negative_part
#print axioms Paper.actual_literal_step05_finite_error
