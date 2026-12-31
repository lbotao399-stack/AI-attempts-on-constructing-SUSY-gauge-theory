import ChargeLimit.FluxMatrix

/-! Entrywise convergence of the four scalar readings suffices.
The normalizing constant may be any strictly positive real number. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux

variable {p : Fin 4 → ℝ} {c : ℝ}

lemma test_limit {M : ℕ → Block}
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 ((c : ℂ) * target p i j)))
    (u : Spinor) :
    Tendsto (fun n => test u (M n)) atTop (𝓝 ((c : ℂ) * (2 * Spectral.weight (spin u) p))) := by
  rw [← target_test]
  unfold test
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun j _ => ?_
  rw [mul_left_comm (c:ℂ)]
  exact (h i j).const_mul _

lemma halfspace {M : ℕ → Block} (hc : 0 < c)
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 ((c : ℂ) * target p i j)))
    (u : Spinor) (hp : ∀ n, 0 ≤ (test u (M n)).re) :
    Rep.Half (spin u) p := by
  have he := (continuous_re.tendsto _).comp (test_limit h u)
  have hb := ge_of_tendsto he (Eventually.of_forall hp)
  simp only [mul_re,ofReal_re,ofReal_im,re_ofNat,im_ofNat,zero_mul,sub_zero] at hb
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hb hc) zero_lt_two

/-- A convergence test on finite vectors, with no flux limit in the completion. -/
def Squares (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (p : Fin 4 → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ a b : ℕ → Fin 2 → D, ∀ i j,
    Tendsto (fun n => G (b n i) (S t 0 (b n j)) + G (a n j) (S t 0 (a n i)))
      atTop (𝓝 ((c : ℂ) * target p i j))

theorem Squares.half (h : Squares G S t p) (hg : Gram G) (w : ShiftLaw G S)
    (ht : 0 < t) (u : Spinor) : Rep.Half (spin u) p := by
  obtain ⟨c,hc,a,b,he⟩ := h
  refine halfspace (M:=fun n => square (w.translated ht 0) (a n) (b n)) hc
    (fun i j => ?_) u (fun n => positive w hg ht u _ _)
  simpa only [square,w.translated_apply] using he i j

end Flux
end ChargeLimit.Heat
