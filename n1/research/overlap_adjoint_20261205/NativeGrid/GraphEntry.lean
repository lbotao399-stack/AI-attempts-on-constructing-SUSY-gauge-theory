import StationaryRows

/-!
# Pull back the infinite graph formula without dropping any term
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
open XuGap.ActualMagneticGraphInverse (geomTail)
variable {n : ℕ} [NeZero n] {D W : ℝ} {U : Config n}
variable {G : Matrix (FullIndex n) (FullIndex n) ℂ}
variable (M N : Matrix (FullIndex n) (FullIndex n) ℂ)

theorem pull_one (n : ℕ) [NeZero n] :
    pullMatrix (1 : Matrix (FullIndex n) (FullIndex n) ℂ) = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [pullMatrix,Matrix.one_apply_eq,mul_one]
    rw [mul_comm,phase_star]
  · simp [pullMatrix,Matrix.one_apply,e]

theorem pull_pow (k : ℕ) : pullMatrix (M^k) = (pullMatrix M)^k := by
  induction k with
  | zero => simp only [pow_zero,pull_one]
  | succ k h => rw [pow_succ,pull_mul,h,pow_succ]

theorem pull_neg : pullMatrix (-M) = -(pullMatrix M) := by
  ext i j
  simp [pullMatrix]

theorem pull_tail : pullMatrix (geomTail M) = geomTail (pullMatrix M) := by
  ext i j
  change spinPhase i.2.1 * (∑' k : ℕ, ((-M)^(k+1)) (nativeSlot n i) (nativeSlot n j)) *
    star (spinPhase j.2.1) = ∑' k : ℕ, ((-pullMatrix M)^(k+1)) i j
  rw [←tsum_mul_left,←tsum_mul_right]
  apply tsum_congr
  intro k
  change pullMatrix ((-M)^(k+1)) i j = _
  rw [pull_pow,pull_neg]

theorem pull_graph :
    pullMatrix (graphF M N) = graphF (pullMatrix M) (pullMatrix N) := by
  simp only [graphF,pull_mul,pull_add,pull_star,pull_one,pull_tail]

def terminalGraph (k : ℕ) (U : Config n) (G : Matrix (FullIndex n) (FullIndex n) ℂ) : Op n :=
  let P := occupiedNative k (seam U)
  pullMatrix (graphF P (graphC P G))

theorem terminal_graph (k : ℕ) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t : nativeTime D W n) (s : Stationary G W) :
    terminalGraph k U G = (sampledBand k p h t s).F := by
  unfold terminalGraph
  rw [pull_graph]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pull_one
#print axioms XuGap.MagneticGrid.pull_pow
#print axioms XuGap.MagneticGrid.pull_neg
#print axioms XuGap.MagneticGrid.pull_tail
#print axioms XuGap.MagneticGrid.pull_graph
#print axioms XuGap.MagneticGrid.terminal_graph
