import XuGap.CapLift
import XuGap.FieldShell

/-!
# Odd transfer bounds and the strict timelike estimate from one field

One fixed reference form in the rotated axes supplies both the unit
frame and the time-smeared vacuum vector at every boost energy. The cap rotations
and the boosts are in the physical representation of the sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {e : GapScale} {D Y : ℝ → H →L[ℂ] H} {r C j : ℝ} {m : ℕ}
    {P R : S.resolution.smooth → S.resolution.smooth → ℂ} (T : CapLift X.action)
    (g : SliceGrowth D m C)
    (hl : SliceLocalized S e X.ground g X.fields r true (timeBump columnBump))
    (h : SliceEntry S e D P)
    (a : SliceEntry S e Y R)
    (hb : ∀ E : ℝ, 0 < E → E ≤ 1 → ∃ B : AdaptedBoost X.action E, BoostEntry B j R P)

include hl T h in
theorem ContinuumSector.odd_interior :
    ∃ B : InteriorFrame H, B.T = (S.rescale e).spatialSpec ∧
      B.b = D 1 X.fields.vacuum := by
  have hv := hl 0 (X.fields.vacuum : H)
  have he : (S.input e).includeBand X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (S.cut_ground X.ground e.property.1.le)
  rw [he] at hv
  exact S.column_frame e X.ground g h (T.vacuum e X hv)

include hl T h a hb in
theorem ContinuumSector.odd_family :
    Nonempty (OddShellFamily (fun E => S.interior (E*e)) (X.fields.vacuum : H)
      j (columnOdd C m r) (sliceTranslate S e Y)) := by
  classical
  obtain ⟨F,hT,hv⟩ := X.odd_interior T g hl h
  choose B hB using hb
  let U (E : ℝ) : H ≃ₗᵢ[ℂ] H :=
    if h : 0 < E ∧ E ≤ 1 then (X.action.motion (B E h.1 h.2).g).W
    else LinearIsometryEquiv.refl ℂ H
  refine ⟨{
    regular := fun E he _ => S.moving_regular _ (mul_pos he e.property.1).le _
    frame := fun E he hu => Classical.choice ((B E he hu).odd X.ground g hl he hu a h (hB E he hu))
    interior := {
      frame := F
      boost := U
      cov := ?_
      U := fun x => S.motionEquiv ((e:ℝ)⁻¹ • x)
      move := fun _ _ _ => S.projected_motion X.ground e Y _
    }
  }⟩
  intro E he hu
  simp only [U,dif_pos (show 0 < E ∧ E ≤ 1 from ⟨he,hu⟩),hT,hv]
  exact (B E he hu).vacuum he hu a h (hB E he hu) _ X.ground (X.fixed _)

#print axioms XuGap.ContinuumSector.odd_interior
#print axioms XuGap.ContinuumSector.odd_family

end XuGap
