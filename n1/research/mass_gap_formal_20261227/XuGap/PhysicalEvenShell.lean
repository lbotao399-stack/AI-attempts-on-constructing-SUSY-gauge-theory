import XuGap.SpinColumnCut

/-!
# The even patch and its strict estimate from two inner fields

The charges, null derivative, timelike projection and scaled units
are fixed by the sector. The two variations refer to one even form.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


structure OddReading (e : GapScale) (j C r : ℝ) (m : ℕ) (D : ℝ → H →L[ℂ] H) where
  form : S.resolution.smooth → S.resolution.smooth → ℂ
  entry : SliceEntry S e D form
  reference : S.resolution.smooth → S.resolution.smooth → ℂ
  rotated : ℝ → H →L[ℂ] H
  read : SliceEntry S e rotated reference
  growth : SliceGrowth rotated m C
  localized : SliceLocalized S e X.ground growth X.fields r true (timeBump columnBump)
  boost : ∀ E : ℝ, 0 < E → E ≤ 1 → ∃ B : AdaptedBoost X.action E, BoostEntry B j form reference

variable {X} {e : GapScale} {u : WeylPair} {j C r : ℝ} {m : ℕ}
    {D : ℝ → H →L[ℂ] H} (T : CapLift X.action)

include T in
theorem OddReading.realize (h : OddReading X e j C r m D) :
    Nonempty (OddShellFamily (fun E => S.interior (E*e)) (X.fields.vacuum : H)
      j (columnOdd C m r) (sliceTranslate S e D)) :=
  X.odd_family T h.growth h.localized h.read h.entry h.boost

include T in
theorem ContinuumSector.even_family (hu : spinRay u 0 = 1)
    (h : OddReading X e (j+1/2) C r m (variationSlice (X.columnQ e u) D))
    (k : OddReading X e (j+1/2) C r m (variationSlice (X.columnBar e u) D)) :
    Nonempty (EvenShellFamily (fun E => S.interior (E*e)) (X.fields.vacuum : H)
      j (columnOdd C m r) (spinRay u) (sliceTranslate S e D)) := by
  have q := h.realize T
  have b := k.realize T
  have qe : sliceTranslate S e (variationSlice (X.columnQ e u) D) =
      fun E x => bandAct (X.columnQ e u E) false (sliceTranslate S e D E x) :=
    funext fun E => funext (slice_variation e (X.column_exchange e u E).1
      fun y => (X.column_motion e u E y).1)
  have be : sliceTranslate S e (variationSlice (X.columnBar e u) D) =
      fun E x => bandAct (X.columnBar e u E) false (sliceTranslate S e D E x) :=
    funext fun E => funext (slice_variation e (X.column_exchange e u E).2
      fun y => (X.column_motion e u E y).2)
  rw [qe] at q
  rw [be] at b
  obtain ⟨A⟩ := q
  obtain ⟨B⟩ := b
  refine ⟨{
    regular := fun E he _ => S.moving_regular _ (mul_pos he e.property.1).le _
    frame := fun E he hh => {
      Q := X.columnQ e u E
      bar := X.columnBar e u E
      P := S.columnMoment e u E
      mixed := X.column_mixed e u he
      boundQ := (X.column_bound e u he hu).1
      boundBar := (X.column_bound e u he hu).2
      deriv := S.column_slope e u D
      innerQ := A.frame E he hh
      innerBar := B.frame E he hh
    }
    interior := {
      Q := X.columnQ e u
      bar := X.columnBar e u
      L := S.columnMoment e u
      mixed := fun _ => X.column_mixed e u
      bound := fun _ he => X.column_bound e u he hu
      zero := fun _ => X.column_zero e u
      preserve := fun _ => X.column_preserve e u
      deriv := fun _ _ _ => S.column_slope e u D
      innerQ := A.interior
      innerBar := B.interior
    }
  }⟩

#print axioms XuGap.OddReading.realize
#print axioms XuGap.ContinuumSector.even_family

end XuGap
