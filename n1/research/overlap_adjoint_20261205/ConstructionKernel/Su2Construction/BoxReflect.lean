import Su2Construction.BoxMirror
import Su2Construction.BoxChart
import Su2Construction.TimeWord

/-! Reflection about the time link costs one extra step. Arbitrary
time words have a common cube determined by the largest shift. -/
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

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}

variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}


theorem cylinder.reflected (h : cylinder d c) :
    cylinder (d+1) (fun r U => star (c r (reflectedLinks U))) := by
  intro r s hr hs U V e
  exact h.conj r s (by omega) (by omega) _ _ e.reflection

theorem boxVector.reflection (h : boxVector d u) :
    boxVector (d+1) (fun r U => reflectedRow r.geometry.n (u r (reflectedLinks U))) := by
  induction h with
  | basis i hi =>
    simp only [box_reflected]
    exact (boxVector.basis (reverseTime i.1 + coverStep 3,i.2.1.rev,i.2.2)
      (hi.reverse.add (step_inCube 3))).const_smul _
  | zero => simpa only [Pi.zero_apply,map_zero] using boxVector.zero (d:=d+1)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact hf.add hg
  | smul hc _ hv =>
    simp only [map_smulₛₗ,starRingEnd_apply]
    exact boxVector.smul hc.reflected hv

theorem boxTest.reflection (h : boxTest d X) :
    boxTest (d+1) (fun r => reflected r (X r)) := by
  induction h with
  | zero =>
    convert boxTest.zero (d:=d+1) using 1
    funext r
    simpa using reflected_smul r 0 (1 : SourcePolynomial r)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,reflected_add]
    exact hf.add hg
  | word c f hc hf =>
    simp only [source_reflected_word]
    exact boxTest.word _ _ hc.reflected (fun i => (hf i.rev).reflection)

theorem boxTest.unit : boxTest d 1 := by
  convert boxTest.word (fun _ _ => 1) (fun _ : Fin 0 => 0) (cylinder.constant 1)
    (fun _ => boxVector.zero) using 1
  funext r U
  simp only [insertion,blade_nil,one_smul,Pi.one_apply]

theorem boxTest.times (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, boxTest d (F i)) (ht : ∀ i, (t i).natAbs ≤ b) :
    boxTest (d+b) (fun r => timeWord r (fun j => F j r) t) := by
  induction k with
  | zero => simp only [timeWord,List.ofFn_zero,List.prod_nil]; exact boxTest.unit
  | succ k ih =>
    have h := ((hf 0).time (t 0)).mono (Nat.add_le_add_left (ht 0) d)
    have g := ih (fun j => F j.succ) (fun j => t j.succ) (fun j => hf j.succ)
      (fun j => ht j.succ)
    simp only [timeWord,List.ofFn_succ,List.prod_cons]
    exact h.mul g

theorem boxTest.reflected_product (h : boxTest d X) (g : boxTest d Y) :
    boxTest (d+1) (fun r => composeChart r (reflected r (X r)) (Y r)) :=
  h.reflection.compose (g.mono d.le_succ)

end XuGap.Su2Construction
end
