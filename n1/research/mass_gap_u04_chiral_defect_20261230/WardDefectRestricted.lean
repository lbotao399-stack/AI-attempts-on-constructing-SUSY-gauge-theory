import XuGap.WardDefectRare
import XuGap.WardDefectCompareLaw
import XuGap.WardDefectBottom

/-!
# The full large-index second moment at degree 8p

The nonzero indices ±2 are excluded explicitly. Adjoint four-divisibility
is never used.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
open XuGap.WardGram (kernel singular)
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (p : ℕ) {b : ℝ}

theorem restricted_index (hm : 0 < m) (hp : 0 < p) (hb : 0 < b) (hmb : m/b ≤ 1/4) :
    Integrable (fun U => chargedSquare (indexValue r U)) (law r m) ∧
    (∫ U, chargedSquare (indexValue r U) ∂law r m) ≤
      16 * (m/b)^2 * mass r.beta m p (8*p) b r.geometry.n / total r.geometry.n r.beta m := by
  apply compare_law r m p (8*p) b hm hp (integrable_charge r m hm charged_continuous)
    (fun _ => charged_nonnegative _)
  intro U hu
  rw [← WardGram.zero_pressure r.beta U m hu hp]
  exact rare_signed (kernel U m) p hp hm.le hb hmb
    (Finset.univ.filter (fun i => singular (kernel U m) i = m))
    (fun i hi => (Finset.mem_filter.mp hi).2.le) _ (index_bottom r U m hu hm.le)

#print axioms XuGap.WardDefect.restricted_index

end XuGap.WardDefect
