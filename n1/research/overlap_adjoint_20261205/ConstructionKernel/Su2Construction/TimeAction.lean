import Su2Construction.TimeGroup
import Su2Construction.TimePresent

/-! Full polynomial identities with any number of periods and mixed degrees. -/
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

theorem exterior_time_add (s t : ℤ) (p : Bra (Slot n)) :
    ExteriorAlgebra.map (timeRow s) (ExteriorAlgebra.map (timeRow t) p) =
      ExteriorAlgebra.map (timeRow (s+t)) p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι => simp only [ExteriorAlgebra.map_apply_ι,time_row_add]
  | mul _ _ ha hb => rw [map_mul,map_mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem exterior_time_zero (p : Bra (Slot n)) :
    ExteriorAlgebra.map (timeRow 0) p = p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι => simp only [ExteriorAlgebra.map_apply_ι,time_row_zero]
  | mul _ _ ha hb => rw [map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,ha,hb]

theorem time_add (r : FixedRegulator) (s t : ℤ) (P : SourcePolynomial r) :
    timeShift r s (timeShift r t P) = timeShift r (s+t) P := by
  funext U
  simp only [timeShift,moveSource,time_cfg_add]
  exact exterior_time_add s t _

theorem time_zero (r : FixedRegulator) (P : SourcePolynomial r) : timeShift r 0 P = P := by
  funext U
  simp only [timeShift,moveSource,time_cfg_zero]
  exact exterior_time_zero _

theorem time_period (r : FixedRegulator) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    timeShift r (r.geometry.n:ℤ) (insertion r c f) = ((-1:ℂ)^k) • insertion r c f := by
  rw [timeShift,source_move_word]
  funext U
  simp only [insertion,Function.comp_apply,time_cfg_period,Pi.smul_apply]
  have h (v : r.slots → ℂ) : (timeMove (r.geometry.n:ℤ)).row v = (-1:ℂ) • v := by
    rw [neg_one_smul]
    exact time_row_period v
  have hh := (ExteriorAlgebra.ιMulti ℂ k (M := Test r.slots)).toMultilinearMap.map_smul_univ
    (fun _ => -1) (f U)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  simp only [h]
  rw [smul_comm ((-1:ℂ)^k)]
  exact congrArg (fun p => c U • p) hh

theorem mirror_square_ext (p : Bra (Slot n)) :
    (liftReverse (mirrorRow n)).action ((liftReverse (mirrorRow n)).action p) = p := by
  refine blade_span p (fun x => (liftReverse (mirrorRow n)).action
    ((liftReverse (mirrorRow n)).action x) = x) ?_ ?_ ?_
  · intro k f
    simp only [lift_reverse_blade,Fin.rev_rev,mirror_row_sq]
  · intro z x hx
    rw [map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,hx]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]

theorem mirror_time_ext (s : ℤ) (p : Bra (Slot n)) :
    (liftReverse (mirrorRow n)).action (ExteriorAlgebra.map (timeRow s) p) =
      ExteriorAlgebra.map (timeRow (-s)) ((liftReverse (mirrorRow n)).action p) := by
  refine blade_span p (fun x => (liftReverse (mirrorRow n)).action
    (ExteriorAlgebra.map (timeRow s) x) =
      ExteriorAlgebra.map (timeRow (-s)) ((liftReverse (mirrorRow n)).action x)) ?_ ?_ ?_
  · intro k f
    simp only [lift_reverse_blade,lift_blade,mirror_time_row]
  · intro z x hx
    rw [map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,hx]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem mirror_time (r : FixedRegulator) (s : ℤ) (P : SourcePolynomial r) :
    mirrorSource r (timeShift r s P) = timeShift r (-s) (mirrorSource r P) := by
  funext U
  simp only [timeShift,moveSource,mirrorSource,mirror_time_cfg]
  exact mirror_time_ext s _

theorem mirror_involution (r : FixedRegulator) (P : SourcePolynomial r) :
    mirrorSource r (mirrorSource r P) = P := by
  funext U
  simp only [mirrorSource,rcfg_rcfg,mirror_square_ext]

theorem reflected_time (r : FixedRegulator) (s : ℤ) (P : SourcePolynomial r) :
    reflected r (timeShift r s P) = timeShift r (-s) (reflected r P) := by
  rw [reflected,reflected,mirror_time,time_add,time_add,add_comm]

theorem reflected_twice (r : FixedRegulator) (P : SourcePolynomial r) :
    reflected r (reflected r P) = P := by
  rw [reflected,reflected,mirror_time,mirror_involution,time_add,add_neg_cancel,time_zero]

theorem time_preserves (s : ℤ) (P : SourcePolynomial r) (μ : ℝ) :
    finiteTest r μ (timeShift r s P) ↔ finiteTest r μ P := by
  constructor
  · rintro ⟨_,h⟩
    have g : Presentation r μ (timeShift r (-s) (timeShift r s P)) _ :=
      move_presentation (timeMove (-s)) h
    rw [time_add,neg_add_cancel,time_zero] at g
    exact ⟨_,g⟩
  · rintro ⟨_,h⟩
    exact ⟨_,move_presentation (timeMove s) h⟩

theorem time_isometry (s : ℤ) (P : SourcePolynomial r) (μ : ℝ) :
    testNorm r μ (timeShift r s P) = testNorm r μ P := by
  unfold testNorm
  congr 1
  refine Set.ext fun a => ⟨fun h => ?_,fun h => move_presentation (timeMove s) h⟩
  have g : Presentation r μ (timeShift r (-s) (timeShift r s P)) a :=
    move_presentation (timeMove (-s)) h
  rwa [time_add,neg_add_cancel,time_zero] at g

theorem reflected_finite (h : finiteTest r μ P) : finiteTest r μ (reflected r P) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,reflected_presentation h⟩

theorem reflected_isometry (P : SourcePolynomial r) (μ : ℝ) :
    testNorm r μ (reflected r P) = testNorm r μ P := by
  unfold testNorm
  congr 1
  refine Set.ext fun a => ⟨fun h => ?_,fun h => reflected_presentation h⟩
  have g := reflected_presentation (show Presentation r μ (reflected r P) a from h)
  rwa [reflected_twice] at g

end XuGap.Su2Construction
end
