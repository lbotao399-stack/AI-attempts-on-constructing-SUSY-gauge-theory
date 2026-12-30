import TargetReconstruction.ConeFromCharges
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Space → H ≃ₗᵢ[ℂ] H}

/-- A real bump gives a complex Schwartz test function. -/
def bumpTest {g : Space → ℝ} (hg : HasCompactSupport g) (hd : ContDiff ℝ ∞ g) : Test :=
  (hg.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)

/-- The smeared translation belongs to the commutative algebra. -/
def smear (h : Rep U) (f : Test) : alg U :=
  ⟨op h (show Integrable ⇑f from f.integrable) continuous_id, op_mem h (show Integrable ⇑f from f.integrable) continuous_id⟩

/-- The physical frequency includes the Fourier normalization. -/
def freq (w : Space) (μ : Fin 4) := 2 * Real.pi * w μ

/-- The inverse Fourier transform at a frequency is the corresponding plane wave integral. -/
theorem wave (f : Test) (w : Space) : 𝓕⁻ f w =
    ∫ a : Space, exp ((∑ μ, a μ * freq w μ : ℝ) * I) * f a := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  funext a
  rw [smul_eq_mul, PiLp.inner_apply, Finset.mul_sum]
  congr 4
  apply Finset.sum_congr rfl
  intro i _
  simp [freq, RCLike.inner_apply]
  ring

/-- Minkowski momentum in Fourier coordinates has reversed space components. -/
def dualPoint (p : Space) : Space :=
  WithLp.toLp 2 fun μ => metric μ * p μ / (2 * Real.pi)

/-- The components of a forward momentum are bounded by its energy. -/
theorem dual_le (p : Space) (hp : 0 ≤ p 3) (hq : 0 ≤ lorentzForm p p) (μ : Fin 4) :
    |freq (dualPoint p) μ| ≤ freq (dualPoint p) 3 := by
  have he : ∀ i, freq (dualPoint p) i = metric i * p i := by
    intro i
    change 2 * Real.pi * (_ / _) = _
    field_simp
  simp [lorentzForm, metric, Fin.sum_univ_four] at hq
  rw [he, he]
  fin_cases μ <;> simp [metric, abs_le] <;>
    (try constructor) <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The spectrum hypothesis kills tests whose inverse transform vanishes at forward momenta. -/
theorem smear_zero (h : Rep U) (hs : ForwardCone U) (f : Test)
    (hf : ∀ p : Space, 0 ≤ p 3 → 0 ≤ lorentzForm p p → 𝓕⁻ f (dualPoint p) = 0) :
    smear h f = 0 := by
  apply Subtype.ext
  ext ψ
  refine hs f (fun p hp hq => ?_) ψ
  refine Eq.trans ?_ (hf p hp hq)
  rw [wave]
  congr 1
  funext a
  have he : ∀ i, freq (dualPoint p) i = metric i * p i := by
    intro i
    change 2 * Real.pi * (_ / _) = _
    field_simp
  simp_rw [he, mul_comm (a _)]
  rw [mul_comm I]
  rfl

/-- A character seeing some test evaluates all tests at one frequency. -/
theorem evaluation (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) (f : Test) (hf : χ (smear h f) ≠ 0) :
    ∃ w : Space, ∀ g : Test, χ (smear h g) = 𝓕⁻ g w := by
  obtain ⟨e, he⟩ := space_char (continuous_value h χ (show Integrable ⇑f from f.integrable) hf)
    (value_add h χ) (norm_value h χ)
  let w : Space := WithLp.toLp 2 fun i => e i / (2 * Real.pi)
  have ew : freq w = e := by
    funext i
    change 2 * Real.pi * (e i / _) = _
    field_simp
  refine ⟨w, fun g => ?_⟩
  rw [wave, ew]
  refine (mul_right_cancel₀ hf (char_op h χ (show Integrable ⇑f from f.integrable) (show Integrable ⇑g from g.integrable) continuous_id)).trans ?_
  congr 1
  funext a
  change g a * Cone.value χ a = _
  rw [he, mul_comm]

/-- Separation by a bump confines every evaluation frequency to the energy bounds. -/
theorem freq_le (h : Rep U) (hs : ForwardCone U) (χ : alg U →ₐ[ℂ] ℂ)
    {w : Space} (hw : ∀ g : Test, χ (smear h g) = 𝓕⁻ g w) (μ : Fin 4) :
    |freq w μ| ≤ freq w 3 := by
  by_contra! bad
  have hn : {x : Space | freq x 3 < |freq x μ|} ∈ 𝓝 w :=
    (isOpen_lt (by unfold freq; fun_prop) (by unfold freq; fun_prop)).mem_nhds bad
  obtain ⟨g, hg, hc, hd, _, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hn
  let b := bumpTest hc hd
  have hz : smear h (𝓕 b) = 0 := by
    apply smear_zero h hs
    intro p hp hq
    rw [FourierPair.fourierInv_fourier_eq]
    change (g (dualPoint p) : ℂ) = 0
    apply ofReal_eq_zero.mpr
    by_contra hne
    exact (dual_le p hp hq μ).not_gt (hg (subset_tsupport g hne))
  have hy := hw (𝓕 b)
  rw [hz, map_zero, FourierPair.fourierInv_fourier_eq] at hy
  change (0 : ℂ) = g w at hy
  simp [h1] at hy

end
end TargetReconstruction.Charge
