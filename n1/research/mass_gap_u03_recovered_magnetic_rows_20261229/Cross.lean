import Recovered.Cancel

/-! One upper signal bounds every fixed separated nonnegative test on the comparison filter. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}
open XuGap.MagneticFock947
open Finset
variable (A B : PositivePair)


def difference (A B : PositivePair) (m : ℕ) (L : Micro S) :=
  A.cut true m L * B.volume S false m - B.cut false m L * A.volume S true m

theorem differences (h : translations z₀ D) :
    ∀ᶠ m in atTop, Tendsto (fun t => difference A B m (z₀.stage t)) D (𝓝 0) := by
  obtain ⟨u,hu⟩ := offPeriods_connected.nonempty
  filter_upwards [A.increment h hu,B.increment h hu] with m a b
  have c := ((a true).mul_const (B.volume S false m)).sub
    ((b false).mul_const (A.volume S true m))
  rw [zero_mul,zero_mul,sub_zero] at c
  apply c.congr
  intro t
  unfold difference
  ring

theorem bracket (m : ℕ) (L : Micro S) :
    A.read L * B.volume S false m - B.read L * A.volume S true m ≤ difference A B m L :=
  sub_le_sub (mul_le_mul_of_nonneg_right (A.upper m L) (B.vol_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right (B.lower m L) (A.vol_nonneg _ _ _))

theorem compare_cap (h : translations z₀ D) (b : 0 < B.mass S)
    {c : ℝ} (u : ∀ᶠ t in D, B.read (z₀.stage t) ≤ c) :
    ∃ r : ℝ, ∀ᶠ t in D, A.read (z₀.stage t) ≤ r := by
  obtain ⟨m,e,p⟩ := ((differences A B h).and
    ((B.price S false).eventually (lt_mem_nhds b))).exists
  refine ⟨(1+c*A.volume S true m) / B.volume S false m,?_⟩
  filter_upwards [e.eventually (gt_mem_nhds zero_lt_one),u] with t j k
  have f := (bracket A B m (z₀.stage t)).trans (le_of_lt j)
  rw [le_div_iff₀ p]
  exact (sub_le_iff_le_add.mp f).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right k (A.vol_nonneg _ _ _)))

#print axioms XuGap.MagneticGrid.Recovered.difference
#print axioms XuGap.MagneticGrid.Recovered.differences
#print axioms XuGap.MagneticGrid.Recovered.bracket
#print axioms XuGap.MagneticGrid.Recovered.compare_cap

end XuGap.MagneticGrid.Recovered
end
