import XuGap.Sprint01FlowBalance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A finite-dimensional substitute for interchanging the mass derivative

For each cutoff the mass dependence uses finitely many functions of U.
Inside their span, the integrable functions with vanishing integral form
a closed subspace for pointwise convergence. This does not require a
uniform-in-mass majorant or even integrability of the individual generators.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology Finset

variable {Ω : Type}

def MassSpan (F : ℝ → Ω → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ℝ → ι → ℂ) (f : ι → Ω → ℂ),
    ∀ m u, F m u = ∑ j, c m j * f j u

namespace MassSpan
variable {F G : ℝ → Ω → ℂ}

theorem simple (c : ℝ → ℂ) (f : Ω → ℂ) : MassSpan (fun m u => c m * f u) := by
  refine ⟨Unit, inferInstance, fun m _ => c m, fun _ => f, ?_⟩
  intro m u
  simp

theorem const (f : Ω → ℂ) : MassSpan (fun _ => f) := by
  simpa only [one_mul] using simple (fun _ => 1) f

theorem scalar (c : ℝ → ℂ) : MassSpan (fun m (_ : Ω) => c m) := by
  simpa only [mul_one] using simple c (fun _ : Ω => 1)

theorem add (h : MassSpan F) (g : MassSpan G) :
    MassSpan (fun m u => F m u + G m u) := by
  obtain ⟨ι, hi, c, f, ef⟩ := h
  obtain ⟨κ, hk, d, p, ep⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, fun m => Sum.elim (c m) (d m), Sum.elim f p, ?_⟩
  intro m u
  simp only [ef, ep, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem mul (h : MassSpan F) (g : MassSpan G) :
    MassSpan (fun m u => F m u * G m u) := by
  obtain ⟨ι, hi, c, f, ef⟩ := h
  obtain ⟨κ, hk, d, p, ep⟩ := g
  refine ⟨ι × κ, inferInstance, fun m j => c m j.1 * d m j.2,
    fun j u => f j.1 u * p j.2 u, ?_⟩
  intro m u
  dsimp only
  rw [ef, ep, Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem sumFinite {I : Type} (s : Finset I) (f : I → ℝ → Ω → ℂ) (h : ∀ i, MassSpan (f i)) :
    MassSpan (fun m u => ∑ i ∈ s, f i m u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem prodFinite {I : Type} (s : Finset I) (f : I → ℝ → Ω → ℂ) (h : ∀ i, MassSpan (f i)) :
    MassSpan (fun m u => ∏ i ∈ s, f i m u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

variable [MeasurableSpace Ω]

def zeroReads (μ : Measure Ω) : Submodule ℂ (Ω → ℂ) where
  carrier f := Integrable f μ ∧ (∫ u, f u ∂μ) = 0
  zero_mem' := by
    change Integrable (fun _ : Ω => (0:ℂ)) μ ∧ (∫ _ : Ω, (0:ℂ) ∂μ) = 0
    simp
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    simp only [Pi.add_apply, integral_add hf.1 hg.1, hf.2, hg.2, add_zero]
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.smul c, ?_⟩
    simp only [Pi.smul_apply, integral_smul, hf.2, smul_zero]

theorem integralDerivative {μ : Measure Ω} {Y : Ω → ℂ} (h : MassSpan F)
    (null : ∀ᶠ m in 𝓝 (0:ℝ), Integrable (F m) μ ∧ (∫ u, F m u ∂μ) = 0)
    (d : ∀ u, HasDerivAt (fun m => F m u) (Y u) 0) :
    Integrable Y μ ∧ (∫ u, Y u ∂μ) = 0 := by
  obtain ⟨ι, hi, c, f, ef⟩ := h
  let S := Submodule.span ℂ (Set.range f)
  letI : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  let K := S ⊓ zeroReads μ
  have hk : ∀ᶠ m in 𝓝 (0:ℝ), F m ∈ K := by
    filter_upwards [null] with m hm
    refine ⟨?_, hm⟩
    have e : F m = ∑ j, c m j • f j := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ef]
    rw [e]
    exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have lim : Tendsto (fun m : ℝ => ((m⁻¹:ℝ):ℂ) • (F m - F 0)) (𝓝[≠] 0) (𝓝 Y) := by
    apply tendsto_pi_nhds.mpr
    intro u
    simpa only [zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (d u))
  have hq : ∀ᶠ m : ℝ in 𝓝[≠] 0, ((m⁻¹:ℝ):ℂ) • (F m - F 0) ∈ K := by
    filter_upwards [hk.filter_mono nhdsWithin_le_nhds] with m hm
    exact K.smul_mem _ (K.sub_mem hm hk.self_of_nhds)
  have hY : Y ∈ K := K.closed_of_finiteDimensional.mem_of_tendsto lim hq
  exact hY.2

end MassSpan
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.MassSpan
#print axioms XuGap.Sprint01.MassSpan.simple
#print axioms XuGap.Sprint01.MassSpan.const
#print axioms XuGap.Sprint01.MassSpan.scalar
#print axioms XuGap.Sprint01.MassSpan.add
#print axioms XuGap.Sprint01.MassSpan.mul
#print axioms XuGap.Sprint01.MassSpan.sumFinite
#print axioms XuGap.Sprint01.MassSpan.prodFinite
#print axioms XuGap.Sprint01.MassSpan.zeroReads
#print axioms XuGap.Sprint01.MassSpan.integralDerivative
