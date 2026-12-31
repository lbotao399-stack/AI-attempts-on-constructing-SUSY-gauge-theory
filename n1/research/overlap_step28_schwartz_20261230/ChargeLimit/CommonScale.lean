import ChargeLimit.Sparse
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! The scales can be chosen independently of the sector. The
observables being squeezed need not themselves be measurable. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace ChargeLimit
variable {S : Type*} [MeasurableSpace S] {P : Measure S}

/-- An upper bound for the mean square, with the majorant integrable. -/
def SmallMean (P : Measure S) (x : S → ℂ) (ε : ℝ) : Prop :=
  ∃ b : S → ℝ, Integrable b P ∧ (∫ s, b s ∂P) ≤ ε ∧ ∀ᵐ s ∂P, ‖x s‖^2 ≤ b s

lemma small_subseq {x : ℕ → S → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, SmallMean P (x k) ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ s ∂P, Summable (fun n => ‖x (φ n) s‖^2) := by
  obtain ⟨φ,hφ,ha⟩ := extraction_forall_of_eventually
    (fun n => h ((1/2)^n) (by positivity))
  unfold SmallMean at ha
  choose b hb hi he using ha
  have hu : ∑' n, eLpNorm (b n) 1 P ≠ ∞ := by
    have hv := summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
    apply ne_top_of_le_ne_top hv.tsum_ofReal_ne_top
    refine ENNReal.tsum_le_tsum (fun n => ?_)
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hb n)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (hi n)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [he n] with s hs
    exact Real.norm_of_nonneg ((sq_nonneg _).trans hs)
  have hs := summable_norm_of_tsum_eLpNorm_ne_top (le_refl 1) (fun n => (hb n).1) hu
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hs,ae_all_iff.mpr he] with s ht he'
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ht
  exact fun n => (he' n).trans (Real.le_norm_self _)

theorem common_scale {x : ℕ → S → ℂ} {c : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, SmallMean P (fun s => x k s - c) ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ s ∂P, Tendsto (fun n => x (φ n) s) atTop (𝓝 c) := by
  obtain ⟨φ,hφ,ha⟩ := small_subseq (x:=fun k s => x k s - c) h
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ha] with s hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt

end ChargeLimit
