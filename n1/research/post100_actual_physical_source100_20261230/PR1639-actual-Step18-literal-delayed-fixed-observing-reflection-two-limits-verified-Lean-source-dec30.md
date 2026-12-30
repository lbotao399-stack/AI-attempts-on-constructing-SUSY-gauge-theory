Exact Lean v4.32 trust-zero warningsAsError PASS, delayed receiver. SHA256 d853589dbed1b29a1e701880313065efe29a40f83f05f086f595638b2f72b7e3, olean 830b0eb4bff7f003bf1d54d5e5293a3f5720d6d27d0b6b4bf548b2ac5c554f83, log 93095468a86e565c8b1702c924eb2e9fa0b2b622ea6651d8f77197f022fb3fae. Conditional actual literal auxiliary Gram receiver: first fixed observing t, cutoff n to infinity, then t to infinity and physical period. Error r_p(t) tends to zero, epsilon_{p,t,ij}(n) tends to zero for fixed t; no uniform t needed. Actual D01 source comparison has precisely this order. No native construction of auxiliary Gram or error estimates asserted. Exact source and replay output:

import Step18ReflectionLimit

namespace Paper
open Matrix Complex Filter
open scoped Topology
noncomputable section
set_option simprocs false

/-- Finite word-family coefficient cost of a common entrywise error.
It is independent of all microscopic cutoffs and observing scales. -/
def reflectedErrorCost {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖v i‖ * ‖v j‖

theorem reflectedGramEval_error {m : ℕ}
    (G A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) (δ : ℝ)
    (e : ∀ i j, ‖G i j - A i j‖ ≤ δ) :
    ‖reflectedGramEval G v - reflectedGramEval A v‖ ≤ δ * reflectedErrorCost v := by
  have eq : reflectedGramEval G v - reflectedGramEval A v =
      ∑ i, ∑ j, star (v i) * (G i j - A i j) * v j := by
    unfold reflectedGramEval
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  calc
    ‖∑ i, ∑ j, star (v i) * (G i j - A i j) * v j‖ ≤
      ∑ i, ‖∑ j, star (v i) * (G i j - A i j) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖star (v i) * (G i j - A i j) * v j‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, δ * (‖v i‖ * ‖v j‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,norm_star]
      calc
        ‖v i‖ * ‖G i j - A i j‖ * ‖v j‖ ≤ ‖v i‖ * δ * ‖v j‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e i j) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by simp [reflectedErrorCost,Finset.mul_sum]

/-- Exact order of observing scale and microscopic cutoff in the
actual auxiliary comparison: keep observing scale t fixed as the
physical cutoff n tends to infinity, THEN send t to infinity.
No uniform-in-t finite-depth convergence or diagonal guessed. -/
theorem reflectedGramPositive_delayed_auxiliary {m : ℕ}
    (G : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (A : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) (δ : ℕ → ℝ)
    (h : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (H i j)))
    (e : ∀ t i j, ∀ᶠ n in atTop, ‖G n i j - A t n i j‖ ≤ δ t)
    (small : Tendsto δ atTop (𝓝 0))
    (p : ∀ t n, ReflectedGramPositive (A t n)) :
    ReflectedGramPositive H := by
  intro v
  let C := reflectedErrorCost v
  have g := reflectedGramEval_tendsto G H h v
  have gr := (continuous_re.tendsto _).comp g
  have gi := (continuous_abs.tendsto _).comp ((continuous_im.tendsto _).comp g)
  have each (t : ℕ) : -(δ t * C) ≤ (reflectedGramEval H v).re ∧
      |(reflectedGramEval H v).im| ≤ δ t * C := by
    have ht : ∀ᶠ n in atTop, ∀ i j, ‖G n i j - A t n i j‖ ≤ δ t :=
      eventually_all.mpr (fun i => eventually_all.mpr (fun j => e t i j))
    have lo : ∀ᶠ n in atTop, -(δ t * C) ≤ (reflectedGramEval (G n) v).re := by
      filter_upwards [ht] with n hn
      have bound := reflectedGramEval_error (G n) (A t n) v (δ t) hn
      have r := (Complex.abs_re_le_norm (reflectedGramEval (G n) v - reflectedGramEval (A t n) v)).trans bound
      rw [Complex.sub_re] at r
      have rr := (abs_le.mp r).1
      change -(δ t * C) ≤ _ at rr
      linarith [(p t n v).1]
    have hi : ∀ᶠ n in atTop, |(reflectedGramEval (G n) v).im| ≤ δ t * C := by
      filter_upwards [ht] with n hn
      have bound := reflectedGramEval_error (G n) (A t n) v (δ t) hn
      have r := (Complex.abs_im_le_norm (reflectedGramEval (G n) v - reflectedGramEval (A t n) v)).trans bound
      rw [Complex.sub_im,(p t n v).2,sub_zero] at r
      exact r
    exact ⟨ge_of_tendsto gr lo,le_of_tendsto gi hi⟩
  have d : Tendsto (fun t => δ t * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using small.mul_const C
  have dneg : Tendsto (fun t => -(δ t * C)) atTop (𝓝 0) := by
    simpa only [neg_zero] using d.neg
  have r := le_of_tendsto' dneg (fun t => (each t).1)
  have i := ge_of_tendsto' d (fun t => (each t).2)
  exact ⟨r,abs_eq_zero.mp (le_antisymm i (abs_nonneg _))⟩

/-- D01 same-law comparison has a delayed error plus a vanishing
microscopic error for each fixed retained observing scale. Convert
the exact two-part control to an eventual entry bound with a small
extra margin, without strengthening to a uniform estimate. -/
theorem delayed_error_eventual {m : ℕ}
    (G : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (A : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (r : ℕ → ℝ) (ε : ℕ → Fin m → Fin m → ℕ → ℝ)
    (small : Tendsto r atTop (𝓝 0))
    (he : ∀ t i j, Tendsto (ε t i j) atTop (𝓝 0))
    (err : ∀ t i j, ∀ᶠ n in atTop, ‖G n i j - A t n i j‖ ≤ r t + ε t i j n) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t i j, ∀ᶠ n in atTop, ‖G n i j - A t n i j‖ ≤ δ t := by
  let δ : ℕ → ℝ := fun t => r t + 1/((t:ℝ)+1)
  have q : Tendsto (fun t : ℕ => ((t:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨δ,?_,?_⟩
  · simpa only [δ,one_div,add_zero] using small.add q
  intro t i j
  have hp : 0 < 1/((t:ℝ)+1) := by positivity
  have le := (he t i j).eventually (gt_mem_nhds hp)
  filter_upwards [err t i j,le] with n h₁ h₂
  exact h₁.trans (by dsimp [δ]; linarith [h₂.le])

/-- Actual author lattice source receiver in D01's real order of
limits, with the two-part normalized source error. Each entry is the
literal finite marked source list, same actual law, same actual
coupling/cutoff/renormalization at that index. The analytic error and
auxiliary positivity must still be supplied by that actual proof. -/
theorem actual_literal_reflection_delayed_two_limits {m : ℕ}
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (c : SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (terms : Fin m → Fin m → List LiteralGramTerm)
    (F : ℕ → LiteralGramTerm → ℂ) (Ffinal : LiteralGramTerm → ℂ)
    (A : ℕ → ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (r : ℕ → ℕ → ℝ) (ε : ℕ → ℕ → Fin m → Fin m → ℕ → ℝ)
    (cut : ∀ p i j t, t ∈ terms i j → Tendsto
      (fun n => latticeCorrelation (N:=N p n) (a p n) (β p n) c (Z p n) t.labels t.profile)
      atTop (𝓝 (F p t)))
    (small : ∀ p, Tendsto (r p) atTop (𝓝 0))
    (he : ∀ p t i j, Tendsto (ε p t i j) atTop (𝓝 0))
    (err : ∀ p t i j, ∀ᶠ n in atTop,
      ‖literalGramRead (N p n) (a p n) (β p n) c (Z p n) (terms i j) - A p t n i j‖ ≤
      r p t + ε p t i j n)
    (aux : ∀ p t n, ReflectedGramPositive (A p t n))
    (vol : ∀ i j t, t ∈ terms i j → Tendsto (fun p => F p t) atTop (𝓝 (Ffinal t))) :
    (∀ p, ReflectedGramPositive (fun i j => continuumGramRead (F p) (terms i j))) ∧
    ReflectedGramPositive (fun i j => continuumGramRead Ffinal (terms i j)) := by
  have hfixed (p : ℕ) :
      ReflectedGramPositive (fun i j => continuumGramRead (F p) (terms i j)) := by
    let G : ℕ → Matrix (Fin m) (Fin m) ℂ :=
      fun n i j => literalGramRead (N p n) (a p n) (β p n) c (Z p n) (terms i j)
    obtain ⟨δ,hd,ed⟩ := delayed_error_eventual G (A p) (r p) (ε p) (small p) (he p) (err p)
    apply reflectedGramPositive_delayed_auxiliary G (A p) _ δ _ ed hd (aux p)
    intro i j
    exact literalGramRead_tendsto (N p) (a p) (β p) c (Z p) (terms i j) (F p) (cut p i j)
  refine ⟨hfixed,?_⟩
  apply reflectedGramPositive_limit (fun p i j => continuumGramRead (F p) (terms i j)) _
  · intro i j
    exact continuumGramRead_tendsto (terms i j) F Ffinal (vol i j)
  · exact hfixed

end
end Paper
#print axioms Paper.reflectedGramEval_error
#print axioms Paper.reflectedGramPositive_delayed_auxiliary
#print axioms Paper.delayed_error_eventual
#print axioms Paper.actual_literal_reflection_delayed_two_limits
'Paper.reflectedGramEval_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.reflectedGramPositive_delayed_auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.delayed_error_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.actual_literal_reflection_delayed_two_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
