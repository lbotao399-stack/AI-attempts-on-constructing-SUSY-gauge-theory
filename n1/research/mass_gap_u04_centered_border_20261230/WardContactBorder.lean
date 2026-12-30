import XuGap.WardContactContractions
import XuGap.WardContactContinuity

/-!
# The centered determinant on actual links, including singular vacuum

The corrected lower border vanishes at mass one. Both the correction
and the reading are defined before taking the zero-mass limit.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualFilledCenteredNative948 XuGap.WardGram
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
    (f : Fin k → NativeRow n)

attribute [local instance] slot_nonzero

theorem positive_border (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    LatticeGap.berezin U m (centered (List.ofFn f)) ^ 2 = (augmented U m f).det := by
  have h : vacuum U m ^ 2 = (kernel U m).det :=
    pfaffian_square _ (slot_even _) (skew_majorana β U m ha)
  rw [positive_read β U m e ha hm,mul_pow,h,scalar_square _ (centered_skew β U m e ha hm),
    physical_schur _ _ _ (actual_unit β U m e ha hm)]

theorem centered_border (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) :
    LatticeGap.berezin U m (centered (List.ofFn f)) ^ 2 = (augmented U m f).det := by
  have hd := continuous_augmented U f
  have hw := (berezin_continuous U (centered (List.ofFn f))).pow 2
  have h : m ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi,Set.mem_Ici]
  apply closure_minimal _ (isClosed_eq hw hd) h
  intro x hx
  exact positive_border β U x f e ha hx

theorem weighted_border (e : Even n) (hm : 0 ≤ m) :
    ((gaugeDensity β U:ℂ) * LatticeGap.berezin U m (centered (List.ofFn f))) ^ 2 =
      (gaugeDensity β U:ℂ)^2 * (augmented U m f).det := by
  by_cases ha : gaugeDensity β U = 0
  · simp [ha]
  rw [mul_pow,centered_border β _ _ _ e ha hm]

#print axioms XuGap.WardContact.positive_border
#print axioms XuGap.WardContact.centered_border
#print axioms XuGap.WardContact.weighted_border

end XuGap.WardContact
