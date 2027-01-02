import ExactContacts.APSymmetry
import ExactContacts.GaugeTube

/-!
# The spanning-tree volume law in the actual four-antiperiodic measure
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]
open MeasureTheory XuGap.OriginalMeasure XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01 XuGap.MagneticGrid
open Marked
variable {β r : ℝ} {U V : Config n}

attribute [local instance] linkProb

def shiftLinks (n : ℕ) : Config n ≃ᵐ Config n :=
  MeasurableEquiv.piCongrRight fun l : Link n =>
    MeasurableEquiv.mulRight (LatticeDag.Periodic.step l.1 l.2)

omit [NeZero n] in
theorem shift_eq (A : Config n) : shiftLinks n A = seam A := by
  funext ⟨x,i⟩
  rw [seam_eq,LatticeDag.Periodic.seamLink_eq]
  rfl

theorem shift_preserving (n : ℕ) :
    MeasurePreserving (shiftLinks n) (linkMeasure n) (linkMeasure n) :=
  measurePreserving_pi (α:=fun _ : Link n => SU2) (β:=fun _ => SU2)
    (fun _ => gaugeHaar) (fun _ => gaugeHaar)
    (f:=fun l u => u * LatticeDag.Periodic.step l.1 l.2)
    fun _ => measurePreserving_mul_right _ _

omit [NeZero n] in
theorem shifted_patch (A : Config n) (r : ℝ) :
    shiftLinks n ⁻¹' patch A r = patch ((shiftLinks n).symm A) r := by
  obtain ⟨B,rfl⟩ := (shiftLinks n).surjective A
  ext W
  rw [Set.mem_preimage,MeasurableEquiv.symm_apply_apply,patch_mem,patch_mem]
  apply forall_congr'
  intro l
  change ‖fundamental (W l * LatticeDag.Periodic.step l.1 l.2) -
    fundamental (B l * LatticeDag.Periodic.step l.1 l.2)‖ < r ↔ _
  rw [chord_right]

theorem ap_tree (e : Even n) (A : Config n) (β r : ℝ) :
    (∫ U in patch A r, apWeight β U ∂linkMeasure n) ≤
      linkFraction r ^ (n^4-1) * ‖denominator (n:=n) β 0‖ := by
  have d := shift_preserving n
  have k : Integrable (apWeight β) (linkMeasure n) :=
    (ap_continuous n β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←ap_integral e,←d.integral_comp' (apWeight β),
    ← (d.restrict_preimage (patch_measurable A r)).integral_comp' (apWeight β),
    shifted_patch]
  exact tree_ceiling _ (apWeight β ∘ shiftLinks n)
    ((d.integrable_comp k.aestronglyMeasurable).mpr k)
    (fun _ => ap_positive _ _) (fun g B => by
      simp only [Function.comp_apply,shift_eq,ap_invariant g B e]) r

end ExactContacts.Radial
