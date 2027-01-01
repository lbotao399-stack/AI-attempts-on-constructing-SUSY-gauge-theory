import TargetFree.ShortDistance

/-! From the price in (9) to a single finite comparison. The constants are entry dependent. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

def price (x : ℝ) : ℝ := Real.exp (-((1 + Real.log (Real.log x)) ^ 4))

theorem price_zero {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => price (x n)) atTop (𝓝 0) := by
  have l := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx)
  have t : Tendsto (fun n => 1 + Real.log (Real.log (x n))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ l
    filter_upwards with n
    exact le_add_of_nonneg_left zero_le_one
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (n := 4) (by decide)).comp t))

theorem prices {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {D : ℕ → Matrix Panel Panel ℂ} {H : Matrix Panel Panel ℂ}
    (h : ∀ i j, ∃ C : ℝ, ∀ᶠ q in atTop, ‖D q i j - H i j‖ ≤ C * price (x q))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ q in atTop, close (D q) H ε := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨C,c⟩ := h i j
  have l : Tendsto (fun q => C * price (x q)) atTop (𝓝 0) := by
    simpa using (price_zero hx).const_mul C
  filter_upwards [c,l.eventually (ge_mem_nhds he)] with q hq hε
  exact hq.trans hε

theorem seen_of_limit (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {F G : Tests} (sep : ∀ i j, Separated (F i) (G j))
    {u : Panel → Bare} {v : Labels → Bare} {a b : Panel → ℂ}
    {H : Matrix Panel Panel ℂ} {ε : ℝ} (he : 0 < ε)
    (e : close (subtracted W ι F G u v a b) H (ε/2)) :
    seen p N c β mix φ ψ F G u v H ε := by
  haveI := stages_neBot
  rw [rebase] at e
  unfold seen
  refine (frequently_curry_iff (fun t : ℕ × ℕ => ∃ l r, close
    (subtracted (finiteWord p N c β mix φ ψ t) id F G u v l r) H ε)).mp ?_
  apply Filter.Eventually.frequently
  filter_upwards [covariance_close h hp hS hW sep u v (half_pos he)] with t ht
  let D := finiteWord p N c β mix φ ψ t
  refine ⟨leftValues D id F u - (leftValues W ι F u - a),
    rightValues D id G v - (rightValues W ι G v - b),?_⟩
  change close (subtracted D id F G u v _ _) H ε
  rw [rebase,sub_sub_cancel,sub_sub_cancel]
  refine close_shift ?_ e
  intro i j
  rw [norm_sub_rev]
  exact ht i j

end
end TargetFree

#print axioms TargetFree.price
#print axioms TargetFree.price_zero
#print axioms TargetFree.prices
#print axioms TargetFree.seen_of_limit
