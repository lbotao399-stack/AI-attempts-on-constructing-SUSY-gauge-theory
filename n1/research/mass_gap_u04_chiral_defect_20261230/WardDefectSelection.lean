import XuGap.WardDefectMass
import XuGap.WardDefectSigned
import XuGap.OverlapIndex

/-!
# Quantitative selection rule on the actual finite regulator

A signed index discrepancy costs the square root of the corresponding
power of m/t. The kinetic clipping reference is unchanged.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
open XuGap.ActualFilledCenteredNative948
namespace XuGap.WardDefect

variable {k : ℕ} (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig) (m : ℝ)
    (s : Fin k → ℤ) (f : Fin k → r.slots → ℂ)
    (hu : gaugeDensity r.beta U ≠ 0) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f i ᵥ* chir = (s i:ℂ) • f i)

def mismatch := (indexValue r U - ∑ i, s i).natAbs

include hu hs hf

theorem count_mismatch : mismatch r U s ≤ defect U m f := by
  have h := physical_missing s f hf U hu m hs
  rw [axial_index r U hu,← Int.cast_sub,Complex.intCast_re] at h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [mismatch,Int.cast_natAbs, Int.cast_abs,defect_eq]
  exact h

theorem selection {t : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hmt : m ≤ t)
    {p : ℕ} (hp : 0 < p) :
    ‖LatticeGap.berezin U m (centered (List.ofFn f))‖ ≤
      pressure (kernel U m) p t * (∏ i, Real.sqrt (|1-m| * t⁻¹) * len (f i)) *
        Real.sqrt ((m/t) ^ mismatch r U s) := by
  apply (WardDefect.soft r.beta U m f r.geometry.even hu hm ht hp).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pressure_nonneg _ _ _)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)))
  exact Real.sqrt_le_sqrt (pow_le_pow_of_le_one (div_nonneg hm ht.le)
    ((div_le_one ht).mpr hmt) (count_mismatch r U m s f hu hs hf))

#print axioms XuGap.WardDefect.mismatch
#print axioms XuGap.WardDefect.count_mismatch
#print axioms XuGap.WardDefect.selection

end XuGap.WardDefect
