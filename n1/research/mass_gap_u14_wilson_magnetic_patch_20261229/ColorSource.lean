import WilsonPatch.ColorSum

/-!
# Gauge invariance for the ordered pair on arbitrary real source arrays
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


theorem rotated_pair (g : Sites n) (a : Roster (physicalPlus n) m)
    (b : Roster P k) (h : P.map (recolor g).toLinearMap = Q) (f t : Site n → ℝ) (c : ℝ) :
    barePair a.ket b.ket f t c = barePair a.ket (rotated g h b).ket f t c :=
  insert_transfer a.ket b.ket (rotated g h b).ket f t c
    (colorPair g) (color_entry g a b h)
    (fun x y => two_colors g x y (rotated g h b).ket)

variable [NeZero n]

theorem color_source (g : Sites n) (A : Config n) (f t : Site n → ℝ) (c : ℝ) :
    barePair (plusKet n) (fineKet (changeFrame (transitions n) g A)) f t c =
      barePair (plusKet n) (fineKet A) f t c := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,b,i⟩ := fine_choice A
  obtain ⟨_,d,h⟩ := fine_choice (changeFrame (transitions n) g A)
  have r := rotated_pair g a b (color_space g A) f t c
  rewrite [roster_unique d (rotated g (color_space g A) b)] at r
  rewrite [e,i,h]
  exact r.symm

theorem color_double (g : Sites n) (A : Config n) (K : ℕ) (c : ℝ) :
    doubleRead K c (changeFrame (transitions n) g A) = doubleRead K c A := by
  rw [doubleRead,doubleRead,color_source]

#print axioms XuGap.MagneticGrid.WilsonPatch.rotated_pair
#print axioms XuGap.MagneticGrid.WilsonPatch.color_source
#print axioms XuGap.MagneticGrid.WilsonPatch.color_double

end XuGap.MagneticGrid.WilsonPatch
