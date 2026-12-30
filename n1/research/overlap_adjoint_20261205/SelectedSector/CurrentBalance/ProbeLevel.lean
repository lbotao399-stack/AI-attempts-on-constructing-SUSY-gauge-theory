import SelectedSector.CurrentLevels

/-! Choose the first scale at which the L^(-2n) error times the cell factor falls below 1/T. The surviving inverse calibration costs at most G L² T times that factor. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {L G T F a : ℝ} {n : ℕ}

theorem probe_level (h : 3 ≤ L) (ht : 1 ≤ T) (hf : 1 ≤ F) :
    ∃ n : ℕ, T*F < (L^2)^n ∧ (L^2)^n ≤ L^2*T*F := by
  have h1 : 1 < L^2 := by nlinarith
  have ex := pow_unbounded_of_one_lt (T*F) h1
  let n := Nat.find ex
  have hn : T*F < (L^2)^n := Nat.find_spec ex
  refine ⟨n,hn,?_⟩
  have hp : 0 < n := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hn
    exact (not_le.mpr hn) (one_le_mul_of_one_le_of_one_le ht hf)
  have h0 : (L^2)^(n-1) ≤ T*F :=
    le_of_not_gt (Nat.find_min ex (show n-1 < n by omega))
  have eq : (L^2)^n = (L^2)^(n-1)*L^2 := by rw [←pow_succ,Nat.sub_add_cancel hp]
  rw [eq,mul_comm (_^(_-1)),mul_assoc (L^2) T]
  exact mul_le_mul_of_nonneg_left h0 (sq_nonneg _)

open LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {U : Fin 4 → TimeCurrent D} {i : ℕ}
    {c : ℕ → ℕ}

structure Calibrated (U : Fin 4 → TimeCurrent D) (i : ℕ) (c : ℕ → ℕ)
    (L G a : ℝ) (n : ℕ) where
  chain : CurrentLevels L G n
  probe : ChargeProbe U i
  scale : probe.level = chain.level n
  first : probe.s = chain.u n 0
  second : probe.t = chain.u n 1
  test : ∃ᶠ j in atTop, probe.atCutoff a (c j)

theorem Calibrated.fixed (p : Calibrated U i c L G a n) :
    1 ≤ G*(L^2)^n*a := by
  obtain ⟨j,hj⟩ := p.test.exists
  exact (by norm_num : (1:ℝ) ≤ 6).trans
    (p.chain.calibration p.probe p.scale p.first p.second hj)

theorem Calibrated.bound (p : Calibrated U i c L G a n)
    (hi : (L^2)^n ≤ L^2*T*F) : 1 ≤ G*L^2*T*F*a := by
  have h := p.fixed
  have hg := p.chain.cost
  have ha : 0 < a := pos_of_mul_pos_right (show 0 < G*(L^2)^n*a by linarith) (by positivity)
  rw [mul_assoc G (L^2),mul_assoc G]
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hg.le) ha.le
  linarith only [h,hn]

#print axioms XuGap.SelectedSector.probe_level
#print axioms XuGap.SelectedSector.Calibrated
#print axioms XuGap.SelectedSector.Calibrated.fixed
#print axioms XuGap.SelectedSector.Calibrated.bound
end XuGap.SelectedSector
