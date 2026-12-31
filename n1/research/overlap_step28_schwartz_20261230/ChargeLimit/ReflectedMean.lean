import ChargeLimit.CommonScale
import ChargeLimit.GramMean

/-! The reflected-square bound is applied separately in each sector.
Only the two *means* are supplied. The normalizing factor is the same
in all sectors and the second moment need only be bounded above. -/
noncomputable section
open Filter MeasureTheory Complex
open scoped Topology ComplexConjugate InnerProductSpace
namespace ChargeLimit
open GNS

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {A B : S → ℂ} {x y : ℂ} {ε : ℝ}

theorem reflected_mean (c : ℂ) (ha : MeanValue P A x) (hb : MeanValue P B y)
    (h : ∀ᵐ s ∂P, ‖A s‖^2 ≤ (B s).re)
    (he : y.re - 2 * (conj c * x).re + ‖c‖^2 ≤ ε) :
    SmallMean P (fun s => A s - c) ε := by
  have hz := ha.scale (conj c)
  have hi : Integrable (fun s => (B s).re) P := hb.integrable.re
  have hj : Integrable (fun s => 2 * (conj c * A s).re) P := hz.integrable.re.const_mul 2
  have hk : Integrable (fun s => (B s).re - 2 * (conj c * A s).re) P := hi.sub hj
  refine ⟨fun s => (B s).re - 2 * (conj c * A s).re + ‖c‖^2,
    (hi.sub hj).add (integrable_const _),?_,?_⟩
  · have hr : (∫ s, (conj c * A s).re ∂P) = (conj c * x).re :=
      (integral_re hz.integrable).trans (congrArg Complex.re hz.mean)
    have hb' : (∫ s, (B s).re ∂P) = y.re :=
      (integral_re hb.integrable).trans (congrArg Complex.re hb.mean)
    dsimp only
    rw [integral_add hk (integrable_const _),integral_sub hi hj,integral_const_mul,
      hb',hr,integral_const,probReal_univ,one_smul]
    exact he
  filter_upwards [h] with s hs
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,show ⟪c,A s⟫_ℂ = A s * conj c from rfl,mul_comm (A s)]
  linarith

lemma mean_slack {u : ℕ → ℂ} {c : ℂ} (hu : Tendsto u atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℂ, y.re ≤ ‖c‖^2 + ε/2 →
      y.re - 2 * (conj c * u n).re + ‖c‖^2 ≤ ε := by
  have ht := (continuous_re.tendsto _).comp (hu.const_mul (conj c))
  have h0 : (conj c * c).re = ‖c‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ofReal_re]
  rw [h0] at ht
  filter_upwards [ht.eventually (lt_mem_nhds (show ‖c‖^2-ε/4 < ‖c‖^2 by linarith))]
    with n hn y hy
  change ‖c‖^2-ε/4 < (conj c * u n).re at hn
  linarith

end ChargeLimit
