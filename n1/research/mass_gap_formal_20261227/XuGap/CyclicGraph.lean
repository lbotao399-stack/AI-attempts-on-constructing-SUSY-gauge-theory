import XuGap.SpectralCoordinates
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The cyclic spectral graph of one vector

Keep both the Hilbert vector and the scalar L² class. Equality of
norms persists on closure, including for a zero cyclic generator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) (y : H)

theorem scalar_square {μ : Measure Momentum} (a : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖a‖^2) = ∫⁻ k, ENNReal.ofReal (‖a k‖^2) ∂μ := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) a a)
  rw [← integral_re (L2.integrable_inner _ _)] at h
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re] at h
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
  rw [h,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => sq_nonneg _)]

theorem JointSpectrum.vector_finite : IsFiniteMeasure (J.vectorMeasure y) :=
  ⟨by rw [J.vector_total]; exact ENNReal.ofReal_lt_top⟩

theorem JointSpectrum.read_addition {f g : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    J.read (fun p => f p + g p) = J.read f + J.read g := by
  have a := J.sub hf (hg.scale (-1))
  rw [J.scale _ hg] at a
  simpa using a

def JointSpectrum.cyclicGraph : Submodule ℂ (H × Lp ℂ 2 (J.vectorMeasure y)) where
  carrier := {z | ∃ f, BoundedSymbol f ∧ J.read f y = z.1 ∧
    (z.2 : Momentum → ℂ) =ᵐ[J.vectorMeasure y] (f ∘ splitPosition)}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨measurable_const,0,by simp⟩,by simp [J.zero],?_⟩
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro a b ⟨f,hf,e,u⟩ ⟨g,hg,r,v⟩
    refine ⟨_,hf.plus hg,by rw [J.read_addition hf hg,ContinuousLinearMap.add_apply,e,r]; rfl,?_⟩
    filter_upwards [Lp.coeFn_add a.2 b.2,u,v] with k hk hu hv
    exact hk.trans (congrArg₂ (· + ·) hu hv)
  smul_mem' := by
    rintro c a ⟨f,hf,e,u⟩
    refine ⟨_,hf.scale c,by rw [J.scale c hf,ContinuousLinearMap.smul_apply,e]; rfl,?_⟩
    filter_upwards [Lp.coeFn_smul c a.2,u] with k hk hu
    exact hk.trans (congrArg (c * ·) hu)

theorem JointSpectrum.cyclic_graph_norm {z} (h : z ∈ J.cyclicGraph y) :
    ‖z.1‖ = ‖z.2‖ := by
  obtain ⟨f,hf,e,u⟩ := h
  have g : ENNReal.ofReal (‖z.1‖^2) = ENNReal.ofReal (‖z.2‖^2) := by
    rw [← e,← J.square_measure hf,scalar_square]
    have a := lintegral_congr_ae (μ := J.vectorMeasure y)
      (show (fun k => ENNReal.ofReal (‖z.2 k‖^2)) =ᵐ[J.vectorMeasure y]
        (fun k => ENNReal.ofReal (‖f (splitPosition k)‖^2)) by
        filter_upwards [u] with k hk
        rw [hk,Function.comp_apply])
    rw [a,vectorMeasure,lintegral_map (f := fun k => ENNReal.ofReal (‖f (splitPosition k)‖^2))
      (((hf.1.comp splitPosition_continuous.measurable).norm.pow_const 2).ennreal_ofReal)
      jointVector.continuous.measurable]
    simp only [Function.comp_apply,split_joint]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp g)

#print axioms XuGap.scalar_square
#print axioms XuGap.JointSpectrum.vector_finite
#print axioms XuGap.JointSpectrum.read_addition
#print axioms XuGap.JointSpectrum.cyclic_graph_norm

end XuGap
