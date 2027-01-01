import Su2Construction.InvariantData
import Su2Construction.MirrorRow

/-! The colour rotation at the reflected site commutes with both
the spin action and the sign of the antiperiodic lift. -/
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

open SeaRoots ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1WilsonFrameU01

omit [NeZero n] in
theorem gauge_row_color (g : Frames n) (v : Test (Slot n)) (i : Slot n) :
    gaugeRow g v i = ∑ c : Fin 3, adMatrix (g i.1) i.2.2 c * v (i.1,i.2.1,c) := by
  rw [gaugeRow,Matrix.vecMulLinear_apply,← Matrix.mulVec_transpose,frame_transpose]
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i.2.1 (Finset.mem_univ _)]
    · simp [frame,blockShift,fiberColor,Matrix.one_apply]
    · intro j _ hj
      simp [frame,blockShift,fiberColor,Matrix.one_apply,Ne.symm hj]
  · intro x _ hx
    simp [frame,blockShift,hx]

theorem move_row_gauge (g : Frames n) (τ : Move n) (v : Test (Slot n)) :
    τ.row (gaugeRow (g ∘ τ.site) v) = gaugeRow g (τ.row v) := by
  funext j
  obtain ⟨i,rfl⟩ := τ.slot.surjective j
  rw [τ.row_at,gauge_row_color,gauge_row_color,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((τ.slot i).1,(τ.slot i).2.1,b) = τ.slot (i.1,i.2.1,b) := rfl
  rw [e,τ.row_at,mul_assoc]
  rfl

theorem mirror_row_gauge (g : Frames n) (v : Test (Slot n)) :
    mirrorRow n (gaugeRow (g ∘ rsite 3) v) = gaugeRow g (mirrorRow n v) := by
  funext j
  obtain ⟨i,rfl⟩ := (mirrorEquiv n).surjective j
  change mirrorRow n (gaugeRow (g ∘ rsite 3) v) (mirrorSlot i) =
    gaugeRow g (mirrorRow n v) (mirrorSlot i)
  rw [mirror_at,gauge_row_color,gauge_row_color,star_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((mirrorSlot i).1,(mirrorSlot i).2.1,b) = mirrorSlot (i.1,i.2.1,b) := rfl
  rw [e,mirror_at,star_mul',mul_assoc,show star (adMatrix ((g ∘ rsite 3) i.1) i.2.2 b) =
    adMatrix ((g ∘ rsite 3) i.1) i.2.2 b from Complex.conj_ofReal _]
  rfl

theorem move_cfg_gauge (g : Frames n) (τ : Move n) (U : Config n) :
    τ.cfg (SeaRoots.gauge g U) = SeaRoots.gauge (g ∘ τ.site) (τ.cfg U) := by
  funext l
  simp only [Move.cfg,SeaRoots.gauge,Function.comp_apply,τ.step]

theorem mirror_cfg_gauge (g : Frames n) (U : Config n) :
    rcfg 3 (SeaRoots.gauge g U) = SeaRoots.gauge (g ∘ rsite 3) (rcfg 3 U) := by
  funext l
  rcases l with ⟨x,d⟩
  by_cases hd : d = 3
  · subst d
    simp only [rcfg_self,SeaRoots.gauge,Function.comp_apply,mul_inv_rev,inv_inv,
      Torus.advance_retreat,rsite_step_self,mul_assoc]
  · simp only [rcfg_other hd,SeaRoots.gauge,Function.comp_apply,rsite_step hd]

end XuGap.Su2Construction
end
