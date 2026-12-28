import LocalBounds.WilsonImage
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
/-! Recover a Wilson word from exponential approximation by a fixed
finite-dimensional subspace. The approximants may be chosen anew at
each radius, with no measurable selection. A single bounded projection
chooses new integrable coefficients and a strongly measurable residual. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {X : ℝ → E}

def Compose.wilsonWidth (X : ℝ → E) : Prop :=
  ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S) (C δ : ℝ), 0 < δ ∧
    ∀ᶠ t in atTop, ∃ y ∈ S, ‖X t - y‖ ≤ C * Real.exp (-δ * t)

theorem Compose.word_width (W : WilsonWord E) : wilsonWidth W.field := by
  obtain ⟨C,δ,hδ,r⟩ := W.decay
  let S := Submodule.span ℂ (Set.range W.O)
  refine ⟨S,FiniteDimensional.span_of_finite ℂ (Set.finite_range W.O),C,δ,hδ,?_⟩
  filter_upwards [r] with t ht
  refine ⟨∑ i, W.c i t • W.O i, S.sum_mem fun i _ =>
    S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩),?_⟩
  simpa only [WilsonWord.field,add_sub_cancel_left] using ht

theorem Compose.wilson_width_map (h : wilsonWidth X) (L : E →L[ℂ] G) :
    wilsonWidth (fun t => L (X t)) := by
  obtain ⟨S,fin,C,δ,hδ,r⟩ := h
  refine ⟨S.map L.toLinearMap,inferInstance,‖L‖*C,δ,hδ,?_⟩
  filter_upwards [r] with t ht
  obtain ⟨y,hy,e⟩ := ht
  refine ⟨L y,⟨y,hy,rfl⟩,?_⟩
  rw [← map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))

theorem Compose.width_word (loc : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable X volume 0 t)
    (meas : AEStronglyMeasurable X (volume.restrict (Ioi 0))) (h : wilsonWidth X) :
    ∃ W : WilsonWord E, W.field = X := by
  obtain ⟨S,fin,C,δ,hδ,r⟩ := h
  obtain ⟨P,fixed⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  let R : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - S.subtypeL.comp P
  let b := Module.finBasis ℂ S
  let c := fun i => ((b.coord i).toContinuousLinearMap.comp P)
  have vanish : ∀ᶠ t in atTop, ‖R (X t)‖ ≤ ‖R‖ * C * Real.exp (-δ*t) := by
    filter_upwards [r] with t ht
    obtain ⟨y,hy,e⟩ := ht
    have zero : R y = 0 := by
      change y - (P (⟨y,hy⟩ : S) : E) = 0
      rw [fixed]
      exact sub_self y
    rw [← sub_zero (R (X t)),← zero,← map_sub,mul_assoc]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  let W : WilsonWord E := {
    n := Module.finrank ℂ S
    c := fun i t => c i (X t)
    O := fun i => b i
    R := fun t => R (X t)
    local_c := fun i t ht => ⟨(c i).integrable_comp (loc t ht).1,(c i).integrable_comp (loc t ht).2⟩
    local_R := fun t ht => ⟨R.integrable_comp (loc t ht).1,R.integrable_comp (loc t ht).2⟩
    measurable := R.continuous.comp_aestronglyMeasurable meas
    decay := ⟨_,_,hδ,vanish⟩ }
  refine ⟨W,?_⟩
  funext t
  have hb := congrArg S.subtype (b.sum_repr (P (X t)))
  rw [map_sum] at hb
  simp only [map_smul] at hb
  change (∑ i, b.repr (P (X t)) i • S.subtype (b i)) +
    (X t - S.subtype (P (X t))) = _
  rw [hb,add_sub_cancel]

#print axioms XuGap.Compose.word_width
#print axioms XuGap.Compose.wilson_width_map
#print axioms XuGap.Compose.width_word
end XuGap
