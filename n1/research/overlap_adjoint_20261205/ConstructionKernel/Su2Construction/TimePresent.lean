import Su2Construction.MirrorRow
import Su2Construction.MoveRead
import Su2Construction.TestBound

/-! Both geometric operations act on each presentation without any
loss, at arbitrary degree and before applying the normalized functional. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable (τ : Move r.geometry.n)

theorem source_move_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    moveSource r τ (insertion r c f) =
      insertion r (c ∘ τ.cfg) (fun U j => τ.row (f (τ.cfg U) j)) := by
  funext U
  simp only [moveSource,insertion,map_smul,lift_blade,Function.comp_apply]

theorem source_mirror_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    mirrorSource r (insertion r c f) =
      insertion r (fun U => star (c (rcfg 3 U)))
        (fun U j => mirrorRow r.geometry.n (f (rcfg 3 U) j.rev)) := by
  funext U
  simp only [mirrorSource,insertion,map_smulₛₗ,starRingEnd_apply,lift_reverse_blade]

theorem source_reflected_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    reflected r (insertion r c f) =
      insertion r (fun U => star (c (reflectedLinks U)))
        (fun U j => reflectedRow r.geometry.n (f (reflectedLinks U) j.rev)) := by
  rw [reflected,timeShift,source_mirror_word,source_move_word]
  rfl

theorem move_agree (h : sameSource r P Q) : sameSource r (moveSource r τ P) (moveSource r τ Q) :=
  fun U hu => congrArg (ExteriorAlgebra.map τ.row) (h _ (by rw [τ.density_cfg]; exact hu))

theorem mirror_agree (h : sameSource r P Q) : sameSource r (mirrorSource r P) (mirrorSource r Q) :=
  fun U hu => congrArg (liftReverse (mirrorRow r.geometry.n)).action
    (h _ (by rw [density_rcfg]; exact hu))

theorem move_presentation (h : Presentation r μ P s) : Presentation r μ (moveSource r τ P) s := by
  induction h with
  | zero => rw [show moveSource r τ 0 = 0 by funext; simp [moveSource]]; exact .zero
  | agree h _ ih => exact ih.agree (move_agree τ h)
  | add _ _ h g => exact (h.add g).agree fun U _ => by simp [moveSource]
  | word c f C L hc hf hC hL bc bf =>
    rw [source_move_word]
    refine .word _ _ C L (hc.comp τ.continuous_cfg.measurable) ?_ hC hL ?_ ?_
    · exact measurable_pi_iff.mpr fun i => τ.continuous_row.measurable.comp
        ((measurable_pi_iff.mp hf i).comp τ.continuous_cfg.measurable)
    · exact fun U hu => bc _ (by rw [τ.density_cfg]; exact hu)
    · intro U hu i
      rw [τ.row_length]
      exact bf _ (by rw [τ.density_cfg]; exact hu) i

theorem mirror_presentation (h : Presentation r μ P s) : Presentation r μ (mirrorSource r P) s := by
  induction h with
  | zero => rw [show mirrorSource r 0 = 0 by funext; simp [mirrorSource]]; exact .zero
  | agree h _ ih => exact ih.agree (mirror_agree h)
  | add _ _ h g => exact (h.add g).agree fun U _ => by simp [mirrorSource]
  | @word k c f C L hc hf hC hL bc bf =>
    rw [source_mirror_word,← Equiv.prod_comp Fin.revPerm (fun j => Real.sqrt μ⁻¹ * L j)]
    refine Presentation.word _ _ C (fun j => L j.rev) ?_ ?_ hC (fun j => hL j.rev) ?_ ?_
    · exact continuous_star.measurable.comp (hc.comp (rcfg_continuous _).measurable)
    · exact measurable_pi_iff.mpr fun i => mirror_continuous.measurable.comp
        ((measurable_pi_iff.mp hf i.rev).comp (rcfg_continuous _).measurable)
    · intro U hu
      rw [norm_star]
      exact bc _ (by rw [density_rcfg]; exact hu)
    · intro U hu i
      rw [mirror_length]
      exact bf _ (by rw [density_rcfg]; exact hu) _

theorem reflected_presentation (h : Presentation r μ P s) : Presentation r μ (reflected r P) s :=
  move_presentation _ (mirror_presentation h)

theorem reflected_mul (r : FixedRegulator) (P Q : SourcePolynomial r) :
    reflected r (P*Q) = reflected r Q * reflected r P := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.mul_apply,AntiLift.mul,map_mul]

theorem reflected_smul (r : FixedRegulator) (z : ℂ) (P : SourcePolynomial r) :
    reflected r (z • P) = star z • reflected r P := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.smul_apply,map_smulₛₗ,
    starRingEnd_apply,map_smul,RingHom.id_apply]

theorem reflected_add (r : FixedRegulator) (P Q : SourcePolynomial r) :
    reflected r (P+Q) = reflected r P + reflected r Q := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.add_apply,map_add]

end XuGap.Su2Construction
end
