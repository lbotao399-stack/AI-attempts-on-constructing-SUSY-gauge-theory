import SelectedSector.ComplexSeries

/-! Nets of coefficient vectors in the image of the prescribed
disk. Their choice can use the two zeroth moments. It is
independent of all higher moments and of the proposed bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Metric
variable {n K : ℕ} {T A ε : ℝ} {S : Set ℂ} {t a : ℂ → ℂ}

def diskVector (t a : ℂ → ℂ) (K : ℕ) (z : ℂ) (j : Fin K) :=
  a z * ((t z)^j.val / j.val.factorial)

theorem coefficient_nodes (ht : ∀ z ∈ S, ‖t z‖ ≤ T) (ha : ∀ z ∈ S, ‖a z‖ ≤ A)
    (K : ℕ) (he : 0 < ε) :
    ∃ c : Set ℂ, c ⊆ S ∧ c.Finite ∧
      ∀ z ∈ S, ∃ y ∈ c, ∀ j < K,
        ‖a z * ((t z)^j / j.factorial) - a y * ((t y)^j / j.factorial)‖ ≤ ε := by
  let f (q : ℂ × ℂ) (j : Fin K) := q.2 * (q.1^j.val / j.val.factorial)
  have fc : Continuous f := continuous_pi fun j => by unfold f; fun_prop
  have compact := ((isCompact_closedBall (0:ℂ) T).prod
    (isCompact_closedBall (0:ℂ) A)).image fc
  have sub : diskVector t a K '' S ⊆
      f '' (closedBall (0:ℂ) T ×ˢ closedBall (0:ℂ) A) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(t z,a z),⟨mem_closedBall_zero_iff.mpr (ht z hz),
      mem_closedBall_zero_iff.mpr (ha z hz)⟩,rfl⟩
  obtain ⟨v,hv,fin,cover⟩ := finite_approx_of_totallyBounded
    (compact.totallyBounded.subset sub) ε he
  have sel : ∀ u : v, ∃ y ∈ S, diskVector t a K y = u.val := fun u => hv u.property
  choose g hg eg using sel
  letI := fin.fintype
  refine ⟨Set.range g,Set.range_subset_iff.mpr hg,Set.finite_range _,fun z hz => ?_⟩
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (cover (Set.mem_image_of_mem _ hz))
  obtain ⟨hv',h⟩ := Set.mem_iUnion.mp hu
  let w : v := ⟨u,hv'⟩
  refine ⟨g w,Set.mem_range_self w,fun j hj => ?_⟩
  have b := (dist_le_pi_dist _ _ (⟨j,hj⟩ : Fin K)).trans (mem_ball.mp h).le
  change dist (diskVector t a K z ⟨j,hj⟩) (w.val ⟨j,hj⟩) ≤ ε at b
  rw [←eg w,dist_eq_norm] at b
  exact b

theorem PlaquetteLaw.cap_power (p : PlaquetteLaw n) (k : ℕ) :
    p.moment k ≤ ((n:ℝ)^4/4800)^k * p.moment 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (p.moment_cap k).trans ?_
    rw [pow_succ' ((n:ℝ)^4/4800) k,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

def coefficientCost (n K : ℕ) (m : ℝ) :=
  ∑ j ∈ Finset.range K, ((n:ℝ)^4/4800)^j * m

theorem PlaquetteLaw.node_error (p : PlaquetteLaw n) {m : ℝ} (hm : p.moment 0 ≤ m)
    (he : 0 ≤ ε) {z y : ℂ} (price : ∀ j < K,
      ‖a z * ((t z)^j / j.factorial) - a y * ((t y)^j / j.factorial)‖ ≤ ε) :
    ‖a z * p.seriesAt K (t z) - a y * p.seriesAt K (t y)‖ ≤ ε * coefficientCost n K m := by
  unfold seriesAt coefficientCost
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [←mul_assoc,←mul_assoc (a y),←sub_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (p.moment_nonneg _)]
  exact mul_le_mul (price j (Finset.mem_range.mp hj)) ((p.cap_power j).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))) (p.moment_nonneg j) he

#print axioms XuGap.SelectedSector.diskVector
#print axioms XuGap.SelectedSector.coefficient_nodes
#print axioms XuGap.SelectedSector.PlaquetteLaw.cap_power
#print axioms XuGap.SelectedSector.coefficientCost
#print axioms XuGap.SelectedSector.PlaquetteLaw.node_error
end XuGap.SelectedSector
