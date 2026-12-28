import StationaryWeight
import StationaryTail
import SampledBand
import XuGap.ActualNativeStationaryRows

/-!
# Construct a stationary input from the original Taylor row records
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeStationaryGraph
open XuGap.ActualNativeBandSpinReality (spinSign spinSign_sq)
open XuGap.ActualNativeQOperatorReality (spinSign_rev)
open XuGap.ActualMagneticGraphBound
variable {n : ℕ} [NeZero n] {c g : ℝ} {G : Matrix (FullIndex n) (FullIndex n) ℂ}
open XuGap.ActualNativeStationaryRows
open XuGap.ActualNativePhysicalSignDefect (nativeRate nativeRate_nonneg)
open XuGap.ActualNativeTorusWeight (torusWeight_ge)
variable {A B C a : ℝ}

def zeroStationary (n : ℕ) [NeZero n] :
    Stationary (0 : Matrix (FullIndex n) (FullIndex n) ℂ) 0 where
  c := nativeRate
  hc := nativeRate_nonneg
  hr := le_rfl
  size := le_rfl
  real := by simp [nativeReal,ActualNativeQuaternionicMatrix.jReal]
  rows := by intro i; simp
  cols := by intro i; simp

/-- The row and column hypotheses concern coefficients before evaluating
the curvature factors. The winding bound uses the actual unsuppressed
factor on each long term. -/
structure TaylorRows (n : ℕ) [NeZero n] (A B C a : ℝ) where
  α : Type
  R : FullIndex n → FullIndex n → Finset α
  t : FullIndex n → FullIndex n → α → RowTerm
  c : ℝ
  hc : 0 ≤ c
  hr : c ≤ nativeRate
  ha : 0 < a
  hA : 0 ≤ A
  hB : 1 ≤ B
  hC : 0 ≤ C
  first : ∀ i j l, ‖(t i j l).first‖ ≤ (if (t i j l).winding then B else C*(n:ℝ)⁻¹^2)
  second : ∀ i j l z, (t i j l).second = some z →
    ‖z‖ ≤ (if (t i j l).winding then B else C*(n:ℝ)⁻¹^2)
  long : ∀ i j l, (t i j l).winding = true → n ≤ (t i j l).radius
  left : ∀ i, ∑ j, stationaryWeight n c i j * ∑ l ∈ R i j,
    ‖(t i j l).coef‖ * Real.exp (a*(t i j l).radius) ≤ A
  right : ∀ j, ∑ i, stationaryWeight n c i j * ∑ l ∈ R i j,
    ‖(t i j l).coef‖ * Real.exp (a*(t i j l).radius) ≤ A

def TaylorRows.matrix (r : TaylorRows n A B C a) := spinAverage (stationaryRows r.R r.t)

def fromRows (r : TaylorRows n A B C a) (h : 2*C ≤ n) :
    Stationary r.matrix (rowPrice A B C a) := by
  have d : 0 ≤ C*(n:ℝ)⁻¹^2 := mul_nonneg r.hC (sq_nonneg _)
  have p (i j : FullIndex n) : 0 ≤ stationaryWeight n r.c i j :=
    zero_le_one.trans (torusWeight_ge n r.c r.hc i.1 j.1)
  have x := stationaryRows_row _ p r.R r.t _ B a A n d (input_small h)
    r.hB r.ha.le r.first r.second r.long r.left
  have y := stationaryRows_col _ p r.R r.t _ B a A n d (input_small h)
    r.hB r.ha.le r.first r.second r.long r.right
  exact ⟨r.c,r.hc,r.hr,rowPrice_nonneg r.hA r.hC,average_real _,
    fun i => (average_row r.hc x i).trans (row_uniform r.hA r.ha),
    fun j => (average_col r.hc y j).trans (row_uniform r.hA r.ha)⟩

theorem paired_rows (r : TaylorRows n A B C a)
    (h : nativeReal (stationaryRows r.R r.t)) : r.matrix = stationaryRows r.R r.t :=
  average_fixed h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.paired_rows
