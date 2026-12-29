import XuGap.ActualStationaryCountableRows948
import XuGap.ActualStationaryGraphReality948
import XuGap.ActualNativeStationaryGraph

/-! Exact native countable row bound: the ORIGINAL rooted cost with the
one-moment factor and recorded radius controls the same evaluated matrix.
No density or stationarity is inferred from an arbitrary fitted matrix. -/
noncomputable section
namespace XuGap.ActualStationaryCountableNative948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualNativeStationaryRows XuGap.ActualMagneticGraphBound
open XuGap.ActualStationaryCountableRows948 XuGap.ActualStationaryGraphReality948
open XuGap.ActualNativeStationaryGraph XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeTorusWeight XuGap.ActualNativePhysicalSignDefect
variable {n : ℕ} [NeZero n] {Λ : Type*}

def rootedCost (a : ℝ) (z : ℂ) (r : ℕ) : ℝ := ‖z‖ * ((1+(r:ℝ))*Real.exp (a*r))
def rootRate (a : ℝ) := min (a/8) nativeRate

theorem rootRate_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ rootRate a :=
  le_min (by positivity) nativeRate_nonneg

theorem rooted_eval_weight {a : ℝ} (ha : 0 < a) (i j : FullIndex n)
    (z : ℂ) (t : RowTerm) (hr : (torusNatDist n i.1 j.1 : ℝ) ≤ 4*t.radius)
    (hcoef : ‖t.coef‖ ≤ ‖z‖) :
    stationaryWeight n (rootRate a) i j * weightedCoeff (a/2) t ≤ rootedCost a z t.radius := by
  have r := mul_le_mul_of_nonneg_right (min_le_left (a/8) nativeRate)
    (Nat.cast_nonneg (α:=ℝ) (torusNatDist n i.1 j.1))
  have q := mul_le_mul_of_nonneg_left hr (show 0 ≤ a/8 by positivity)
  have w : stationaryWeight n (rootRate a) i j * Real.exp (a/2*t.radius) ≤
      (1+(t.radius:ℝ))*Real.exp (a*t.radius) := by
    apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (show 1 ≤ 1+(t.radius:ℝ) by simp))
    rw [stationaryWeight,torusWeight,←Real.exp_add,Real.exp_le_exp,rootRate]
    linarith only [r,q]
  rw [weightedCoeff,rootedCost,mul_left_comm]
  exact mul_le_mul hcoef w (by unfold stationaryWeight torusWeight; positivity) (norm_nonneg _)

theorem root_cost_summable {a : ℝ} (ha : 0 < a) (i j : FullIndex n)
    (z : Λ → ℂ) (t : Λ → RowTerm)
    (hr : ∀ l, (torusNatDist n i.1 j.1 : ℝ) ≤ 4*(t l).radius)
    (hc : ∀ l, ‖(t l).coef‖ ≤ ‖z l‖)
    (hS : Summable (fun l => rootedCost a (z l) (t l).radius)) :
    Summable (fun l => weightedCoeff (a/2) (t l)) := by
  apply Summable.of_nonneg_of_le (fun l => by unfold weightedCoeff; positivity) _ hS
  intro l
  have w := torusWeight_ge n (rootRate a) (rootRate_nonneg ha) i.1 j.1
  exact (le_mul_of_one_le_left (by unfold weightedCoeff; positivity) w).trans
    (rooted_eval_weight ha i j (z l) (t l) (hr l) (hc l))

theorem root_cost_tsum {a : ℝ} (ha : 0 < a) (i j : FullIndex n)
    (z : Λ → ℂ) (t : Λ → RowTerm)
    (hr : ∀ l, (torusNatDist n i.1 j.1 : ℝ) ≤ 4*(t l).radius)
    (hc : ∀ l, ‖(t l).coef‖ ≤ ‖z l‖)
    (hS : Summable (fun l => rootedCost a (z l) (t l).radius)) :
    stationaryWeight n (rootRate a) i j * ∑' l, weightedCoeff (a/2) (t l) ≤
      ∑' l, rootedCost a (z l) (t l).radius := by
  rw [←tsum_mul_left]
  exact ((root_cost_summable ha i j z t hr hc hS).mul_left _).tsum_le_tsum
    (fun l => rooted_eval_weight ha i j (z l) (t l) (hr l) (hc l)) hS

/-- Countable original geometry records; `z` is the pretransport coefficient.
Literal history production of these records remains the primary source. -/
structure NativeRows (n : ℕ) [NeZero n] (Λ : Type*) (A a ε B : ℝ) where
  z : FullIndex n → FullIndex n → Λ → ℂ
  t : FullIndex n → FullIndex n → Λ → RowTerm
  hr : ∀ i j l, (torusNatDist n i.1 j.1 : ℝ) ≤ 4*(t i j l).radius
  hc : ∀ i j l, ‖(t i j l).coef‖ ≤ ‖z i j l‖
  first : ∀ i j l, ‖(t i j l).first‖ ≤ if (t i j l).winding then B else ε
  second : ∀ i j l u, (t i j l).second = some u → ‖u‖ ≤ if (t i j l).winding then B else ε
  wind : ∀ i j l, (t i j l).winding = true → n ≤ (t i j l).radius
  summable : ∀ i j, Summable (fun l => rootedCost a (z i j l) (t i j l).radius)
  left : ∀ i, ∑ j, ∑' l, rootedCost a (z i j l) (t i j l).radius ≤ A
  right : ∀ j, ∑ i, ∑' l, rootedCost a (z i j l) (t i j l).radius ≤ A

variable {A a ε B : ℝ}

def NativeRows.raw (r : NativeRows n Λ A a ε B) := countableRows r.t

theorem NativeRows.raw_bound (r : NativeRows n Λ A a ε B) (ha : 0 < a)
    (he : 0 ≤ ε) (he1 : ε ≤ 1) (hB : 1 ≤ B) :
    rowBound (stationaryWeight n (rootRate a)) r.raw (A*(ε+B^2*Real.exp (-(a/2)*n))) ∧
    colBound (stationaryWeight n (rootRate a)) r.raw (A*(ε+B^2*Real.exp (-(a/2)*n))) := by
  have pw (i j : FullIndex n) : 0 ≤ stationaryWeight n (rootRate a) i j :=
    zero_le_one.trans (torusWeight_ge n _ (rootRate_nonneg ha) i.1 j.1)
  have s (i j : FullIndex n) := root_cost_summable ha i j (r.z i j) (r.t i j) (r.hr i j) (r.hc i j) (r.summable i j)
  have b (i j : FullIndex n) := root_cost_tsum ha i j (r.z i j) (r.t i j) (r.hr i j) (r.hc i j) (r.summable i j)
  exact ⟨countable_row _ pw r.t ε B (a/2) A n he he1 hB (by positivity) r.first r.second r.wind s
      (fun i => (Finset.sum_le_sum (fun j _ => b i j)).trans (r.left i)),
    countable_col _ pw r.t ε B (a/2) A n he he1 hB (by positivity) r.first r.second r.wind s
      (fun j => (Finset.sum_le_sum (fun i _ => b i j)).trans (r.right j))⟩

end XuGap.ActualStationaryCountableNative948
end

#print axioms XuGap.ActualStationaryCountableNative948.rooted_eval_weight
#print axioms XuGap.ActualStationaryCountableNative948.root_cost_summable
#print axioms XuGap.ActualStationaryCountableNative948.root_cost_tsum
#print axioms XuGap.ActualStationaryCountableNative948.NativeRows.raw_bound
