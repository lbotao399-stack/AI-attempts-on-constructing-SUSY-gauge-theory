import ChargeLimit.ShellEventual

/-! Transfer at a fixed probe without a limit assumption on the
unscaled current. The divisor may vary without bound. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {l : Fin k → Paper.Field} {u v : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points (k+1),ℂ)} {K : Set (Points (k+1))} {α : Fin 4} {r : Fin (k+1)}

open LatticeWard (Auxiliary Admissible Calibrated Coefficients divergenceAt)
variable {J : Auxiliary P} {D : Data} {A : Coefficients}

lemma error (h : P.Scaling) (hj : ∀ n, Admissible (J n)) (hl : ∀ n, Local (J n))
    (hp : Allowed P e) (hs : Slow P (price P u v l α)) (r : Fin (k+1)) (hg : TimeOrdered g) :
    Tendsto (fun n => centered P h.cutoff J u v e α r l g n -
      Equation.series P h.cutoff J u v α r l g n) atTop (𝓝 0) := by
  refine (zero h hp hs r hg).congr' ?_
  filter_upwards [compact (l:=l) h hj hl hp hg.1 hg.2] with n hn
  rw [hn u v α r g (Set.Subset.refl _),add_sub_cancel_right]

theorem limit (h : P.Scaling) (hj : ∀ n, Admissible (J n)) (hl : ∀ n, Local (J n))
    (hp : Allowed P e) (hs : Slow P (price P u v l α))
    (ha : Calibrated P J D A α r l) (hg : TimeOrdered g) :
    Tendsto (centered P h.cutoff J u v e α r l g) atTop (𝓝 (divergenceAt D A α r l g)) := by
  simpa only [zero_add,sub_add_cancel] using
    (error h hj hl hp hs r hg).add (Equation.limit ha h hj hg u v)

theorem divide {x y : ℕ → ℂ} (h : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (d : ℕ → ℂ) (hd : ∀ n, 1 ≤ ‖d n‖) :
    Tendsto (fun n => x n / d n) atTop (𝓝 0) ↔ Tendsto (fun n => y n / d n) atTop (𝓝 0) := by
  have he : Tendsto (fun n => x n / d n - y n / d n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
    rw [← sub_div,norm_div]
    exact div_le_self (norm_nonneg _) (hd n)
  constructor
  · intro ht
    simpa only [sub_sub_cancel,sub_zero] using ht.sub he
  intro ht
  simpa only [sub_add_cancel,zero_add] using he.add ht

end ChargeLimit.Separated
