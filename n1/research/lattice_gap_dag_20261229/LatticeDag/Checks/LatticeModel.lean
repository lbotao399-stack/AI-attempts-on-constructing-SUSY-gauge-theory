import LatticeDag.Split.Lattice

/-! # Check: the lattices of the notes carry a family of couplings

The bare coupling is the one-loop value plus the coupling `δ` of the family. It has the exact shift between boxes. So `Lattices`, `CouplingShift` and all clauses of `CouplingFamily`
can hold together, for every `j`, `K` and `l > 0`. The coupling of the notes is another one, and the other estimates are not claimed for this model. -/

noncomputable section

open scoped Topology
open Filter Set LatticeGap

namespace LatticeDag.Energy.LatticeModel

variable (j l : ℕ)

def run (i N : ℕ) : ℝ := 3 / Real.pi ^ 2 * (Real.log 32 + (j + i + l * N) * Real.log 3)

theorem run_nonneg (i N : ℕ) : 0 ≤ run j l i N := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 32 by norm_num)
  have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  unfold run; positivity

theorem log_spacing (N : ℕ) : Real.log (1 / (1 / (32 * 3 ^ j * 3 ^ (l * N)))) = Real.log 32 + (j + l * N) * Real.log 3 := by
  rw [one_div_one_div, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

variable {l} (hl : 0 < l)
include hl

theorem log_lim : Tendsto (fun N : ℕ => Real.log 32 + ((j : ℝ) + l * N) * Real.log 3) atTop atTop := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have : Tendsto (fun N : ℕ => (l * Real.log 3) * (N : ℝ) + (Real.log 32 + j * Real.log 3)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  exact this.congr fun N => by ring

def tr (δ : ℝ) : Trajectory where
  a N := 1 / (32 * 3 ^ j * 3 ^ (l * N))
  a_pos N := by positivity
  a_lim := by
    have h : Tendsto (fun N : ℕ => (1 / (32 * 3 ^ j) : ℝ) * ((1 / 3 : ℝ) ^ l) ^ N) atTop (𝓝 (1 / (32 * 3 ^ j) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) hl.ne')).const_mul _
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    rw [← pow_mul, one_div_pow]; field_simp
  side i := 3 ^ i
  side_lim := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  lattice i N := ⟨32 * 3 ^ (j + i + l * N), (by norm_num : 2 ≤ 32 * 1).trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))),
    ⟨16 * 3 ^ (j + i + l * N), by ring⟩⟩
  lattice_side i N := by push_cast; rw [pow_add, pow_add]; field_simp; ring
  β i N := run j l i N + max δ 0
  β_nonneg i N := add_nonneg (run_nonneg j l i N) (le_max_right _ _)
  β_run i := by
    have h := log_lim j hl
    have e : Tendsto (fun N : ℕ => 3 / Real.pi ^ 2 + (3 / Real.pi ^ 2 * (i * Real.log 3) + max δ 0) / (Real.log 32 + ((j : ℝ) + l * N) * Real.log 3)) atTop
        (𝓝 (3 / Real.pi ^ 2 + 0)) := (h.const_div_atTop _).const_add _
    rw [add_zero] at e
    refine e.congr' ?_
    filter_upwards [h.eventually_gt_atTop 0] with N hN
    rw [log_spacing, eq_div_iff hN.ne', add_mul, div_mul_cancel₀ _ hN.ne', run]; ring
  m _ _ := 0
  m_nonneg _ _ := le_rfl
  m_lim i K := by simp

def fam : CouplingFamily where
  lo := 0
  hi := 1
  lt := one_pos
  tr := tr j hl
  a_common _ _ := rfl
  side_common _ _ := rfl
  rate := ⟨1, one_pos, 1, fun i N x hx y hy _ => by
    have e : (tr j hl y).β i N - (tr j hl x).β i N = 1 * (y - x) := by
      change (_ + max y 0) - (_ + max x 0) = _
      rw [max_eq_left hx.1, max_eq_left hy.1]; ring
    exact ⟨e.ge, e.le⟩⟩

theorem lattices : Lattices (fam j hl) j l := ⟨hl, fun _ => rfl, fun _ => rfl⟩

theorem shift (K : ℕ) {C₁ : ℝ} (h0 : 0 ≤ C₁) : CouplingShift (fam j hl) l K C₁ := fun i N δ _ => by
  refine ⟨δ, ⟨by linarith, le_rfl⟩, ?_⟩
  change run j l (i + l * K) N + _ = run j l i (N + K) + _
  unfold run; push_cast; ring

end LatticeDag.Energy.LatticeModel

#print axioms LatticeDag.Energy.LatticeModel.lattices
#print axioms LatticeDag.Energy.LatticeModel.shift
