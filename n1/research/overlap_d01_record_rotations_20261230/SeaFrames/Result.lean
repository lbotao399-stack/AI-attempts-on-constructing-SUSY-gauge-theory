import SeaFrames.Sharp

/-! For every admissible record containing this one path sign, complex and nonnegative scores have sharp optima. The same event works for all such records. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

include hs in
theorem binary_recovery (hne : x ≠ y) (hf : Controlled s f A)
    (fi : Rooted (x,a) f) {σ : ℝ} (hc : Chiral s f σ)
    {m : MeasurableSpace (Field s × ℝ)} (hm : m ≤ full s)
    (hk : Measurable[m] (signTag p a b)) :
    let g := pairedFamily s (reroot p a b f)
    best s f g m = budget s f ∧
    IsGreatest (positive_scores s f g m) (budget s f / 2) := by
  dsimp only
  have hw := paired_control (controlled_root p a b hf)
  have hn := (tv_pos hs f (pairedFamily s f)).trans_eq (partner_tv hs hc)
  have e : best s f (pairedFamily s (reroot p a b f)) m = budget s f := by
    refine le_antisymm ((best_le hs hf hw hm).trans_eq ?_) ((restricted_optimum hs hf hw hm).2 ?_)
    · rw [switch_tv hs p a b hne, partner_tv hs hc]
    · exact ⟨_,hk,fun P => (tag_norm p a b P).le,by
        rw [signed_read hs p a b hne, chiral_word hs hc, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hn]⟩
  refine ⟨e,⟨_,half_meas hk,fun P => event_interval (event p a b P),?_⟩,?_⟩
  · rw [event_exact hs p a b hne hf fi hc, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hn, Complex.norm_two]
  · rintro _ ⟨q,hq,bt,rfl⟩
    have t := interval_bound hs hf hw hm hq bt
    change ‖_‖ ≤ (best s f (pairedFamily s (reroot p a b f)) m +
      ‖physical s f (reroot p a b f)‖) / 2 at t
    rwa [e, ordered_zero hs (pair_ne hne) fi (new_root p a b fi), norm_zero, add_zero] at t

include hs in
theorem height_plus_sign (hne : x ≠ y) (hf : Controlled s f A)
    (fi : Rooted (x,a) f) {σ : ℝ} (hc : Chiral s f σ) :
    let g := pairedFamily s (reroot p a b f)
    best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
    best s f g (MeasurableSpace.comap (signTag p a b) inferInstance) = budget s f ∧
    IsGreatest (positive_scores s f g (MeasurableSpace.comap (signTag p a b) inferInstance))
      (budget s f / 2) :=
  ⟨height_zero hs hf (controlled_root p a b hf) (pair_ne hne) fi (new_root p a b fi),
    binary_recovery hs p a b hne hf fi hc (tag_meas p a b).comap_le
      (Measurable.of_comap_le le_rfl)⟩

#print axioms XuGap.SeaFrames.binary_recovery
#print axioms XuGap.SeaFrames.height_plus_sign

end XuGap.SeaFrames
