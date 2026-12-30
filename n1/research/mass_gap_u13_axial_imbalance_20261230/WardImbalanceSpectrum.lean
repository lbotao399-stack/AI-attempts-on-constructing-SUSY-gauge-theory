import XuGap.WardImbalanceDetect
import XuGap.WardImbalanceAngles

/-!
# A fixed lower mass on any one level controls the sum of the pure scalars
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def phaseSamples (a : ℤ) (n : ℕ) (t A B D : ℝ) :=
  ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
    project r m (tone t i j) a ≤ Real.exp (D-damping (tone t i j)*(A+B))

theorem coefficient_bound {q A B D k d : ℝ} (hq : 0 < q) (h₁ : q ≤ 1)
    (hD : 0 ≤ D) (hk : 0 < k) (hd : k ≤ d)
    (he : q ≤ Real.exp (D-d*(A+B))) :
    A+B ≤ (D-Real.log q)/k := by
  apply (le_div_iff₀ hk).mpr
  by_cases h : 0 ≤ A+B
  · linarith only [mul_le_mul_of_nonneg_right hd h,(Real.log_le_iff_le_exp hq).mpr he]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hk.le).trans
    (sub_nonneg.mpr ((Real.log_nonpos hq.le h₁).trans hD))

variable (hm : 0 < m)
include hm

theorem detected_bound {n : ℕ} (hn : 0 < n) {a : ℤ} {q t A B D : ℝ}
    (hq : 0 < q) (h₁ : q ≤ 1) (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D) (hp : q+1/(n:ℝ) < atom r m a) (hc : phaseSamples r m a n t A B D) :
    A+B ≤ (D-Real.log q)/damping t := by
  obtain ⟨i,hi,j,hj,hne,h⟩ := detect_rate r m hm hn hq.le t hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk := damping_pos ht (by linarith only [mul_le_mul_of_nonneg_right hn' ht.le,hπ])
  exact coefficient_bound hq h₁ hd hk (tone_damping hi hj hne ht hπ)
    (h.le.trans (hc i hi j hj hne))

#print axioms XuGap.WardImbalance.phaseSamples
#print axioms XuGap.WardImbalance.coefficient_bound
#print axioms XuGap.WardImbalance.detected_bound

end XuGap.WardImbalance
