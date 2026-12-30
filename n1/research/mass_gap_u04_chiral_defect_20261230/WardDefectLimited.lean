import XuGap.WardDefectMass
import XuGap.WardDefectBudget
import XuGap.WardDefectFloor
import XuGap.WardDefectStrip

/-!
# Finite activity estimate with every unused singular value retained
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualFilledCenteredNative948
namespace XuGap.WardDefect

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
    (f : Fin k → NativeRow n) (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)

def price := |1-m|^k * (∏ i, len (f i))^2

omit [NeZero n] in
theorem price_nonneg : 0 ≤ price m f :=
  mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)

include e hu hm

theorem all_thresholds {d : ℕ} (hd : d ≤ defect U m f) (t : ℝ) (ht : 0 < t)
    (hmt : m ≤ t) :
    t^(k+d) * ‖LatticeGap.berezin U m (centered (List.ofFn f))‖^2 ≤
      m^d * price m f * ∏ j, max t (singular (kernel U m) j) := by
  rw [price,← mul_assoc (m^d)]
  apply strip _ (fun i => len (f i)) d (abs_nonneg _) ht hm (norm_nonneg _)
  apply (hard β U m f e hu hm ht).trans
  apply mul_le_mul_of_nonneg_left
  · exact Real.sqrt_le_sqrt (pow_le_pow_of_le_one (div_nonneg hm ht.le)
      ((div_le_one ht).mpr hmt) hd)
  · exact mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg
      fun i _ => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _))

theorem limited {d : ℕ} (hd : d ≤ defect U m f) (hm₁ : m ≤ 1)
    {b : ℝ} (hb : 0 < b) (hmb : m ≤ b) :
    let s := singular (kernel U m)
    ∃ u : Finset (Fin (slotCount n)), u.card = min (k+d) (below s b).card ∧
      (∀ i ∈ u, s i < b) ∧ (∀ i ∈ u, ∀ j ∈ uᶜ, s i ≤ s j) ∧
      b^(k+d) * ‖LatticeGap.berezin U m (centered (List.ofFn f))‖^2 ≤
        m^d * price m f * raised s u b :=
  budget _ hm (mass_floor β U m hu hm hm₁) hb hmb (all_thresholds β U m f e hu hm hd)

#print axioms XuGap.WardDefect.price
#print axioms XuGap.WardDefect.price_nonneg
#print axioms XuGap.WardDefect.all_thresholds
#print axioms XuGap.WardDefect.limited

end XuGap.WardDefect
