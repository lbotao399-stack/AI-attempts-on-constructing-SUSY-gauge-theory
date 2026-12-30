import WilsonPatch.ColorRoster
import WilsonPatch.ColorSea

/-!
# Equality of occupied ranges after transport, and the exact vacuum coefficient
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


theorem color_range (g : Sites n) (T : Op n) :
    (occupied T).map (recolor g).toLinearMap = occupied (conjugateColor g T) := by
  ext u
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    refine ⟨onFields (colorBlock g) v,?_⟩
    change onFields (colorBlock g*T*star (colorBlock g)) (onFields (colorBlock g) v) =
      onFields (colorBlock g) (onFields T v)
    rw [onFields_mul,onFields_mul,mul_assoc,color_left,mul_one]
  rintro ⟨v,rfl⟩
  refine ⟨_,⟨onFields (star (colorBlock g)) v,rfl⟩,?_⟩
  change onFields (colorBlock g) (onFields T (onFields (star (colorBlock g)) v)) =
    onFields (colorBlock g*T*star (colorBlock g)) v
  rw [onFields_mul,onFields_mul]

variable [NeZero n]

theorem color_space (g : Sites n) (A : Config n) :
    (periodicSpace A).map (recolor g).toLinearMap =
      periodicSpace (changeFrame (transitions n) g A) := by
  rw [periodicSpace,periodicSpace,occupied_frame,color_range]

theorem color_empty (g : Sites n) (A : Config n) :
    emptyRead (changeFrame (transitions n) g A) = emptyRead A := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,b,f⟩ := fine_choice A
  obtain ⟨_,d,h⟩ := fine_choice (changeFrame (transitions n) g A)
  have t := color_wedge g a (color_plus g) (List.ofFn b.v)
  rw [List.map_ofFn] at t
  have q : ⟪(rotated g (color_plus g) a).ket,(rotated g (color_space g A) b).ket⟫_ℂ =
      ⟪a.ket,b.ket⟫_ℂ := t
  rw [roster_unique a,roster_unique d] at q
  rw [emptyRead,emptyRead,e,f,h,q]

#print axioms XuGap.MagneticGrid.WilsonPatch.color_range
#print axioms XuGap.MagneticGrid.WilsonPatch.color_space
#print axioms XuGap.MagneticGrid.WilsonPatch.color_empty

end XuGap.MagneticGrid.WilsonPatch
