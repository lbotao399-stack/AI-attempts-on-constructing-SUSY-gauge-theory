import Su2Construction.BoxAlgebra
import Su2Construction.TimePresent

/-! Translation on the integer cover, compatible with all four
antiperiodic seams, including translations through many periods. -/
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


theorem box_translate (n : ℕ) [NeZero n] (i : CoverSlot) (y : CoverSite) :
    (translate y).row (boxRow n i) = boxRow n (i.1+y,i.2) := by
  have he : (translate (n:=n) y).slot (projectSlot n i) = projectSlot n (i.1+y,i.2) :=
    Prod.ext (project_translate i.1 y) rfl
  funext j
  obtain ⟨j,rfl⟩ := (translate (n:=n) y).slot.surjective j
  rw [Move.row_at,boxRow,boxRow,← he]
  simp only [Pi.single_apply,Equiv.apply_eq_iff_eq]
  split
  · rename_i hj
    rw [hj,sign_translate]
    rfl
  · rw [zero_mul]

theorem agreesIn.translate_cfg {U : Config n} {V : Config l} (ha : agreesIn (d+b) U V)
    (hy : inCube b y) :
    agreesIn d ((translate y).cfg U) ((translate y).cfg V) := by
  intro x hx j
  simp only [Move.cfg,project_translate]
  exact ha _ (hx.add hy) j

theorem cylinder.translate (h : cylinder d a) (hy : inCube b y) :
    cylinder (d+b) (fun r U => a r ((Torus.translate y).cfg U)) := by
  intro r s hr hs U V ha
  exact h r s (by omega) (by omega) _ _ (ha.translate_cfg hy)

theorem boxVector.translate (h : boxVector d u) (hy : inCube b y) :
    boxVector (d+b) (fun r U => (Torus.translate y).row (u r ((Torus.translate y).cfg U))) := by
  induction h with
  | basis i hi =>
    simp only [box_translate]
    exact boxVector.basis (i.1+y,i.2) (hi.add hy)
  | zero => simpa only [Pi.zero_apply,map_zero] using boxVector.zero (d:=d+b)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact hf.add hg
  | smul hc _ hv =>
    simp only [map_smul]
    exact boxVector.smul (hc.translate hy) hv

theorem boxTest.translate (h : boxTest d X) (hy : inCube b y) :
    boxTest (d+b) (fun r => moveSource r (Torus.translate y) (X r)) := by
  induction h with
  | zero =>
    convert boxTest.zero (d:=d+b) using 1
    funext r U
    simp [moveSource]
  | add _ _ hf hg =>
    convert hf.add hg using 1
    funext r U
    simp only [moveSource,Pi.add_apply,map_add]
  | word c f hc hf =>
    simp only [source_move_word]
    exact boxTest.word _ _ (hc.translate hy) (fun j => (hf j).translate hy)

theorem time_inCube (s : ℤ) : inCube s.natAbs (timeVector s) := by
  intro j
  simp only [timeVector,Int.natCast_natAbs]
  split
  · exact le_rfl
  · simp

theorem boxTest.time (h : boxTest d X) (s : ℤ) :
    boxTest (d+s.natAbs) (fun r => timeShift r s (X r)) :=
  h.translate (time_inCube s)

end XuGap.Su2Construction
end
