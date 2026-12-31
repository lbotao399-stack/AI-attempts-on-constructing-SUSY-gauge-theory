import OddVacuum.Tests

/-! At one fixed physical period the volume loss is a fixed power of inverse spacing. All speed statements use the actual trajectory. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

variable {tr : Trajectory} {f g : ℕ → ℝ}

def Swift (tr : Trajectory) (f : ℕ → ℝ) : Prop :=
  ∀ g, Grows tr g → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, |g N| * f N < ε

theorem swift_iff (tr : Trajectory) (f : ℕ → ℝ) (a : ∀ N, 0 ≤ f N) :
    Swift tr f ↔ ∀ k : ℕ, Tendsto (fun N => scale tr N ^ k * f N) atTop (𝓝 0) := by
  constructor
  · intro h k
    apply Metric.tendsto_nhds.mpr
    intro ε p
    have g : Grows tr (fun N => scale tr N ^ k) :=
      ⟨k,Eventually.of_forall fun N => (abs_of_nonneg (pow_nonneg (scale_pos tr N).le k)).le⟩
    filter_upwards [h _ g ε p] with N u
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (a N)]
    exact u
  · rintro h g ⟨k,b⟩ ε p
    filter_upwards [b,(h k).eventually (gt_mem_nhds p)] with N e v
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (a N)) v

theorem box_growth (tr : Trajectory) (i : ℕ) :
    Grows tr (fun N => (tr.size i N:ℝ)) := by
  have u : Grows tr (scale tr) :=
    ⟨1,Eventually.of_forall fun N => by rw [pow_one,abs_of_pos (scale_pos tr N)]⟩
  apply ((growth_const tr (tr.side i)).mul u).mono
  refine Eventually.of_forall fun N => ⟨Nat.cast_nonneg _,?_⟩
  change (tr.size i N:ℝ) ≤ tr.side i * (tr.a N)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (tr.a_pos N)]
  exact (tr.lattice_side i N).le

theorem volume_growth (tr : Trajectory) (i j : ℕ) :
    Grows tr (fun N => (6*(tr.size i N:ℝ)^4)^j) :=
  ((growth_const tr 6).mul ((box_growth tr i).pow 4)).pow j

end OddVacuum

#print axioms OddVacuum.swift_iff
#print axioms OddVacuum.box_growth
#print axioms OddVacuum.volume_growth
