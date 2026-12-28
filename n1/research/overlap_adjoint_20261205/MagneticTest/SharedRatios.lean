import SharedLimits

/-!
# The same strictly positive interval after both quotients and both limits
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

def OrderedBoxes.value (L : OrderedBoxes v w d A l) := L.out.2 / L.out.1
def OrderedBoxes.ratio (L : OrderedBoxes v w d A l) (i : ℕ) := (L.finite i).2 / (L.finite i).1

theorem limits_positive :
    (∀ i, 0 < (L.finite i).1 ∧ 0 < (L.finite i).2) ∧ 0 < L.out.1 ∧ 0 < L.out.2 := by
  have h (x : ℝ × ℝ) (p : x ∈ prices v d) : 0 < x.1 ∧ 0 < x.2 :=
    ⟨(vacuum_price_positive S).trans_le p.1.1,(pair_price_positive v).trans_le p.2.1⟩
  exact ⟨fun i => h _ (L.inner i).1,h _ L.outer.1⟩

theorem ratio_inner (i : ℕ) :
    Tendsto (fun j => (A.fixed (l i) (L.φ j)).quotient (3^p.j)) atTop (𝓝 (L.ratio i)) := by
  have h := (L.inner i).2
  simp_rw [←micro_quotient]
  exact ((continuous_snd.tendsto _).comp h).div ((continuous_fst.tendsto _).comp h) ((limits_positive L).1 i).1.ne'

theorem ratio_outer : Tendsto (fun i => L.ratio (L.ψ i)) atTop (𝓝 L.value) :=
  ((continuous_snd.tendsto _).comp L.outer.2).div ((continuous_fst.tendsto _).comp L.outer.2) (limits_positive L).2.1.ne'

theorem ratio_prices {y : ℝ × ℝ} (h : y ∈ prices v d) :
    y.2 / y.1 ∈ Set.Icc (quotientBound S) (quotientCeiling S d) := by
  have q := (vacuum_price_positive S).trans_le h.1.1
  constructor
  · refine (price_le _ (center v.terminal) v.terminal.chart).trans ?_
    exact (div_le_div_of_nonneg_left (pair_price_positive v).le q h.1.2).trans
      (div_le_div_of_nonneg_right h.2.1 q.le)
  exact (div_le_div_of_nonneg_right h.2.2 q.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg S.hu.le (Real.exp_pos _).le)
      (vacuum_price_positive S) h.1.1)

theorem ratio_both :
    (∀ i, L.ratio i ∈ Set.Icc (quotientBound S) (quotientCeiling S d)) ∧
    L.value ∈ Set.Icc (quotientBound S) (quotientCeiling S d) :=
  ⟨fun i => ratio_prices (L.inner i).1,ratio_prices L.outer.1⟩

theorem ratio_strict : 0 < L.value := (price_positive S).trans_le (ratio_both L).2.1

theorem same_geometry (i : ℕ) :
    Tendsto (fun j => (A.physical (l i) (L.φ j)).spacing) atTop (𝓝 0) ∧
    Tendsto (fun j => (A.fixed (l i) (L.φ j)).spacing) atTop (𝓝 0) ∧
    Tendsto (fun k => (3:ℝ)^(l (L.ψ k))) atTop atTop := by
  have e := common_cutoff A (l i)
  exact ⟨e.2.comp L.fine.tendsto_atTop,e.1.comp L.fine.tendsto_atTop,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp
      (L.base.growth.tendsto_atTop.comp L.large.tendsto_atTop)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.limits_positive
#print axioms XuGap.MagneticGrid.ratio_inner
#print axioms XuGap.MagneticGrid.ratio_outer
#print axioms XuGap.MagneticGrid.ratio_prices
#print axioms XuGap.MagneticGrid.ratio_both
#print axioms XuGap.MagneticGrid.ratio_strict
#print axioms XuGap.MagneticGrid.same_geometry
