import XuGap.ActualNativeOrbitMatrix
import XuGap.ActualUltraLimitIntegral
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
include hp in
theorem nativeOrbitIntegral_tendsto (A : NativeBoundedMap S e) (u : ActualUltraPreHilbert U S e he)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (htight : ∀ δ : ℝ, 0 < δ → ∃ K : Set FourMomentum, IsCompact K ∧ μ.real Kᶜ ≤ δ) :
    Tendsto (fun i => ∫ x,nativeOrbitMatrix U S e he A u i x ∂μ)
      (U : Filter ℕ) (𝓝 (∫ x,nativeActualOrbitMatrix U S e he A u x ∂μ)) := by
  obtain ⟨L,M,hL,hM,hb,hl⟩ := nativeOrbitMatrix_bounds U S e he hp A u
  let f := nativeOrbitMatrix U S e he A u
  let g := nativeActualOrbitMatrix U S e he A u
  have ht (x : FourMomentum) := nativeOrbitMatrix_tendsto U S e he A u x
  have hgLip (x y : FourMomentum) : ‖g x-g y‖ ≤ L*dist x y :=
    le_of_tendsto ((ht x).sub (ht y)).norm (Eventually.of_forall fun i => hl i x y)
  have hgb (x : FourMomentum) : ‖g x‖ ≤ M :=
    le_of_tendsto (ht x).norm (Eventually.of_forall fun i => hb i x)
  have hfc (i : ℕ) : LipschitzWith ⟨L,hL⟩ (f i) :=
    LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_eq_norm]; exact hl i x y)
  have hgc : LipschitzWith ⟨L,hL⟩ g :=
    LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_eq_norm]; exact hgLip x y)
  have hfi (i : ℕ) : Integrable (f i) μ :=
    (integrable_const M).mono' (hfc i).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => hb i x)
  have hgi : Integrable g μ :=
    (integrable_const M).mono' hgc.continuous.aestronglyMeasurable
      (Eventually.of_forall hgb)
  exact actualUltraLimit_integral U f g μ ht L M hL hM hl hb hfi hgi htight

include hp in
theorem nativeOrbitIntegral_bound (A : NativeBoundedMap S e) (u : ActualUltraPreHilbert U S e he)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (htight : ∀ δ : ℝ, 0 < δ → ∃ K : Set FourMomentum, IsCompact K ∧ μ.real Kᶜ ≤ δ)
    (C : ℝ)
    (hlo : ∀ᶠ i in (U : Filter ℕ), 0 ≤ (∫ x,nativeOrbitMatrix U S e he A u i x ∂μ).re)
    (hhi : ∀ᶠ i in (U : Filter ℕ),
      (∫ x,nativeOrbitMatrix U S e he A u i x ∂μ).re ≤ C*‖u.seq.val i‖^2) :
    0 ≤ (∫ x,nativeActualOrbitMatrix U S e he A u x ∂μ).re ∧
      (∫ x,nativeActualOrbitMatrix U S e he A u x ∂μ).re ≤ C*‖embed U S e he u‖^2 := by
  have ht := (Complex.continuous_re.tendsto _).comp
    (nativeOrbitIntegral_tendsto U S e he hp A u μ htight)
  refine ⟨ge_of_tendsto ht hlo,?_⟩
  have hu := (Complex.continuous_re.tendsto _).comp (ActualBandSeq.tendsto_inner U u.seq u.seq)
  have hu' : Tendsto (fun i => ‖u.seq.val i‖^2) (U : Filter ℕ)
      (𝓝 (‖embed U S e he u‖^2)) := by
    have hnorm : (⟪embed U S e he u,embed U S e he u⟫_ℂ).re = ‖embed U S e he u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [← hnorm,embed_inner]
    have heq (i : ℕ) : (⟪u.seq.val i,u.seq.val i⟫_ℂ).re = ‖u.seq.val i‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    simpa only [Function.comp_def,heq] using hu
  exact le_of_tendsto_of_tendsto ht (hu'.const_mul C) hhi

#print axioms XuGap.ActualUltraPreHilbert.nativeOrbitIntegral_tendsto
#print axioms XuGap.ActualUltraPreHilbert.nativeOrbitIntegral_bound
end ActualUltraPreHilbert
end XuGap
