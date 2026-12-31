import XuGap.DisplacementError
import XuGap.RootTest

/-!
# The error on the original shell in the two-site relation
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable {χ : CompactTransfer} {v : Momentum}
    {R : ℝ} {w : ℂ} {Q : ℝ → H →L[ℂ] H}
    {M : ℝ → ℝ → ℝ → H →L[ℂ] H}
    {W Y Z : ℝ → ℝ → H →L[ℂ] H}
    {O V : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable
  {T : Type} [AddCommGroup T] [Module ℂ T]
  {E s : ℝ} {a : Momentum → H →L[ℂ] H}

theorem shell_offset (χ : CompactTransfer) (τ : ℝ) (u : Momentum)
    (f : Momentum → H →L[ℂ] H) (hτ : 0 < τ) :
    offsetRead (fun z => f (τ⁻¹ • z)) (τ • u) χ =
      shellRead χ.test τ (fun x => f (x+u)) := by
  have h := hτ.ne'
  unfold offsetRead shellRead
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_add,inv_smul_smul₀ h,smul_comm,shellShift_apply,smul_smul]

theorem shell_root (χ : CompactTransfer) (w : ℂ) (u : Momentum)
    (a' : RegularBand a) (h : 0 < s) :
    w • (shellRead χ.test s (fun x => a (x + (1/2:ℝ) • u)) +
         shellRead χ.test s (fun x => a (x + -((1/2:ℝ) • u)))) =
      shellRead (χ.root w (s • u)).test s a := by
  obtain ⟨C,hC⟩ := a'.bdd
  have hc : Continuous (fun z => a (s⁻¹ • z)) :=
    a'.cont.comp (continuous_const_smul _)
  have hb : ∀ z, ‖a (s⁻¹ • z)‖ ≤ C := fun z => hC _
  have e := offsetRead_root χ w (s • u) hc hb
  rw [smul_comm (1/2:ℝ) s,← smul_neg, shell_offset χ s ((1/2:ℝ) • u) _ h,
    shell_offset χ s (-((1/2:ℝ) • u)) _ h] at e
  rw [e]
  simpa only [smul_zero,add_zero] using shell_offset (χ.root w (s • u)) s 0 a h

end XuGap
