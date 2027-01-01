import Su2Construction.BoxAlgebra
import Su2Construction.WickContact

/-! With diameter below the period the signed lifts have precisely
the same site, color, and spin contact as the integer generators. -/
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


theorem boxRow_single (n : ℕ) [NeZero n] (i : CoverSlot) :
    boxRow n i = liftSign n i.1 • (Pi.single (projectSlot n i) 1 : Test (Slot n)) := by
  rw [boxRow,← Pi.single_smul',smul_eq_mul,mul_one]

theorem box_contact (hn : 2*d < n) (i j : CoverSlot)
    (hi : inCube d i.1) (hj : inCube d j.1) :
    contactForm n (boxRow n i) (boxRow n j) =
      if i.1 = j.1 ∧ i.2.2 = j.2.2 then chargeSpin i.2.1 j.2.1 else 0 := by
  have he : projectSite n i.1 = projectSite n j.1 ↔ i.1 = j.1 :=
    ⟨project_injective hn hi hj,congrArg _⟩
  rw [boxRow_single,boxRow_single,map_smul,map_smul,LinearMap.smul_apply,contact_site]
  simp only [projectSlot,he,smul_smul]
  split
  · rename_i ha
    rw [ha.1,sign_sq,one_smul]
  · rw [smul_zero]

theorem boxVector.contact_basis (i : CoverSlot) (hi : inCube d i.1) (h : boxVector d v) :
    cylinder d (fun r U => contactForm r.geometry.n (boxRow r.geometry.n i) (v r U)) := by
  induction h with
  | basis j hj =>
    intro r s hr hs U V _
    simp only [box_contact hr i j hi hj,box_contact hs i j hi hj]
  | zero =>
    intro r s hr hs U V _
    simp
  | add _ _ hf hg =>
    intro r s hr hs U V e
    simp only [Pi.add_apply,map_add,hf r s hr hs U V e,hg r s hr hs U V e]
  | smul ha _ ih =>
    intro r s hr hs U V e
    simp only [map_smul,ha r s hr hs U V e,ih r s hr hs U V e]

theorem boxVector.contact (h : boxVector d u) (g : boxVector d v) :
    cylinder d (fun r U => contactForm r.geometry.n (u r U) (v r U)) := by
  induction h with
  | basis i hi => exact contact_basis i hi g
  | zero =>
    intro r s hr hs U V _
    simp
  | add _ _ hf hg =>
    intro r s hr hs U V e
    simp only [Pi.add_apply,map_add,LinearMap.add_apply,hf r s hr hs U V e,hg r s hr hs U V e]
  | smul ha _ ih =>
    intro r s hr hs U V e
    simp only [map_smul,LinearMap.smul_apply,ha r s hr hs U V e,ih r s hr hs U V e]

end XuGap.Su2Construction
end
