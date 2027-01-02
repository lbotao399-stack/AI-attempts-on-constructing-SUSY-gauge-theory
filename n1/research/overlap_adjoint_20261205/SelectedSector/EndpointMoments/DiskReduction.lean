import SelectedSector.DiskNodes

/-! Choose the degree and the test points before evaluating the
positive-degree insertions. The same finite list works for both
choices of boundary condition. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {S : Set ℂ} {t a : ℂ → ℂ} {T A m : ℝ} {n : ℕ}

structure MomentNodes (S : Set ℂ) (t a : ℂ → ℂ) (n : ℕ) (m : ℝ) where
  K : ℕ
  points : Set ℂ
  inside : points ⊆ S
  finite : points.Finite
  bound : ∀ p : PlaquetteLaw n, p.moment 0 ≤ m → ∀ z ∈ S,
    ‖a z * p.tilt (t z) - a z * p.seriesAt K (t z)‖ ≤ 1
  cover : ∀ z ∈ S, ∃ y ∈ points, ∀ p : PlaquetteLaw n, p.moment 0 ≤ m →
    ‖a z * p.seriesAt K (t z) - a y * p.seriesAt K (t y)‖ ≤ 1

theorem moment_nodes (ht : ∀ z ∈ S, ‖t z‖ ≤ T) (ha : ∀ z ∈ S, ‖a z‖ ≤ A)
    (hA : 0 ≤ A) (n : ℕ) (hm : 0 ≤ m) : Nonempty (MomentNodes S t a n m) := by
  obtain ⟨K,large⟩ := pow_unbounded_of_one_lt
    (A * (Real.exp (2*T*((n:ℝ)^4/4800)) * m)) (by norm_num : (1:ℝ) < 2)
  have pos : 0 ≤ coefficientCost n K m :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hp : 0 < 1+coefficientCost n K m := by positivity
  obtain ⟨c,hc,fin,cover⟩ := coefficient_nodes ht ha K (inv_pos.mpr hp)
  refine ⟨K,c,hc,fin,?_,?_⟩
  · intro p h z hz
    refine p.controlled_error (ht z hz) (ha z hz) (le_trans ?_ large.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) hA
  · intro z hz
    obtain ⟨y,hy,near⟩ := cover z hz
    refine ⟨y,hy,fun p h => (p.node_error h (inv_pos.mpr hp).le near).trans ?_⟩
    rw [inv_mul_le_iff₀ hp,mul_one]
    exact le_add_of_nonneg_left one_pos.le

variable (d : MomentNodes S t a n m) (p : PlaquetteLaw n) {M : ℝ}

theorem MomentNodes.forward (h : p.moment 0 ≤ m)
    (test : ∀ y ∈ d.points, ‖a y * p.seriesAt d.K (t y)‖ ≤ M) :
    ∀ z ∈ S, ‖a z * p.tilt (t z)‖ ≤ M + 2 := by
  intro z hz
  obtain ⟨y,hy,cover⟩ := d.cover z hz
  have b := d.bound p h z hz
  have c := cover p h
  linarith only [b,c,test y hy,norm_le_norm_add_norm_sub' (a z * p.tilt (t z))
    (a z * p.seriesAt d.K (t z)),norm_le_norm_add_norm_sub' (a z * p.seriesAt d.K (t z))
      (a y * p.seriesAt d.K (t y))]

theorem MomentNodes.backward (h : p.moment 0 ≤ m)
    (bound : ∀ z ∈ S, ‖a z * p.tilt (t z)‖ ≤ M) :
    ∀ y ∈ d.points, ‖a y * p.seriesAt d.K (t y)‖ ≤ M + 1 := by
  intro y hy
  have b := d.bound p h y (d.inside hy)
  rw [norm_sub_rev] at b
  linarith only [b,bound y (d.inside hy),
    norm_le_norm_add_norm_sub' (a y * p.seriesAt d.K (t y)) (a y * p.tilt (t y))]

#print axioms XuGap.SelectedSector.MomentNodes
#print axioms XuGap.SelectedSector.moment_nodes
#print axioms XuGap.SelectedSector.MomentNodes.forward
#print axioms XuGap.SelectedSector.MomentNodes.backward
end XuGap.SelectedSector
