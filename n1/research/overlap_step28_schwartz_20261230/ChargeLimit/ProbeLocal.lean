import ChargeLimit.ProbeResidual
import ChargeLimit.ProbeTaylor

/-! Uniform bounds on each small set of horizontal derivatives, stable under contractive linear reads. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


lemma Jet.read {g : F → ℝ} {T : E →L[ℝ] F} (hT : ‖T‖ ≤ 1)
    (h : Jet g (T x) A K) : Jet (g ∘ T) x A K := by
  refine ⟨h.smooth.comp T.contDiff,h.a,h.k,fun n hn => ?_⟩
  exact (pull h.smooth T x).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hT)).trans (h.norm _ hn))

variable {g : E × F → ℝ}

lemma per_face (hg : ContDiff ℝ ∞ g) (b : F → ℝ) (hb : ∀ y, 0 ≤ b y)
    (h : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      ‖iteratedFDeriv ℝ n (fun z => g (z,y)) x‖ ≤ C * b y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      Jet (fun z => g (z,y)) x (C * b y) 1 := by
  choose C hC hq using h
  have hs : 0 ≤ ∑ n ∈ Finset.range 4, C n := Finset.sum_nonneg fun i _ => hC i
  refine ⟨1 + ∑ n ∈ Finset.range 4, C n, le_add_of_nonneg_right hs,fun x hx y hy =>
    ⟨hg.comp (contDiff_id.prodMk contDiff_const),mul_nonneg (by positivity) (hb y),
      zero_le_one,fun n hn => ?_⟩⟩
  rw [one_pow,mul_one]
  exact (hq n x hx y hy).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=C) (fun i _ => hC i) (Finset.mem_range.mpr (by omega : n < 4))).trans
      (le_add_of_nonneg_left zero_le_one)) (hb _))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma local_weight (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      Jet (fun z => g (z,y)) x C 1 := by
  simpa only [mul_one] using per_face hg (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [mul_one] using fun n => compact n hg)

lemma local_energy (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      Jet (fun z => residual g (z,y)) x (C * ‖y‖^2) 1 :=
  per_face (residual_smooth hg) _ (fun _ => sq_nonneg _)
    fun n => (residual_vanishes hg).estimate n (residual_smooth hg)

end ChargeLimit.Laplace.Probe
