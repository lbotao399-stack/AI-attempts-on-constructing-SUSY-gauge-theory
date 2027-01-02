import KernelJets.Estimate
import WickJets.Build

/-! All words use identical held positions. Paying for a larger speed changes only the bound and preserves a single neighbourhood. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
variable [DecidableEq ι] {g R L : ℝ} (Z : Displacement chart K u g R D)
    (hg : 0 < g) (hr : 0 ≤ R) (hd : 0 ≤ D)

omit [Fintype ι] [DecidableEq ι] in
include hg hr hd in
theorem offset_cost (le : D ≤ L) {w : E}
    (h : ∀ z i, i ∈ Z.held → ∀ k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (Z.offset z i) w‖ ≤ g * (R * D^k)) :
    ∀ z i, i ∈ Z.held → ∀ k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (Z.offset z i) w‖ ≤ g * (R * L^k) :=
  fun z i hi k p e => (h z i hi k p e).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd le k) hr) hg.le)

def offset (hg : 0 < g) (hr : 0 ≤ R) (hd : 0 ≤ D) (le : D ≤ L) :
    Displacement chart K u g R L where
  held := Z.held
  offset := Z.offset
  center := Z.center
  smooth := Z.smooth
  measured := Z.measured
  velocity := Z.velocity.mono fun _ => offset_cost Z hg hr hd le

omit [Fintype ι] in
include hg hr hd in
theorem same (le : D ≤ L) : (offset Z hg hr hd le).argument = Z.argument := rfl

theorem pay_more {p : ℕ} {x : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ D) :
    D ≤ D*(x+1)^p :=
  le_mul_of_one_le_right hd (one_le_pow₀ (le_add_of_nonneg_left hx))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.offset_cost
#print axioms XuGap.KernelJets.offset
#print axioms XuGap.KernelJets.same
#print axioms XuGap.KernelJets.pay_more
