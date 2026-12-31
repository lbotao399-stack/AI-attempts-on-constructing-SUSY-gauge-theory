import ChargedWave.Coercive

/-! Separate the size needed for a small block from the cost needed to see a lower signal. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

theorem enough {ε : ℝ} (p : 0 < ε) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ 3 * B * (R⁻¹ ^ 2 + R⁻¹ ^ 2) < 8 * ε := by
  have j := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have l := (j.add j).const_mul (3 * B)
  exact ((eventually_gt_atTop (0 : ℝ)).and (l.eventually
    (gt_mem_nhds (show (3:ℝ) * B * (0^2 + 0^2) < 8 * ε by simpa using p)))).exists

theorem inv_cut {B R u t : ℝ} (b : 0 ≤ B) (p : 0 < R) (x : R ≤ u) (y : R ≤ t) :
    3 * B * (u⁻¹ ^ 2 + t⁻¹ ^ 2) ≤ 3 * B * (R⁻¹ ^ 2 + R⁻¹ ^ 2) := by
  have hu := p.trans_le x
  have ht := p.trans_le y
  gcongr

theorem lower_cut {c u d K : ℝ} (p : 0 < u) (h : u ≤ K)
    (t : 4*d * K^2 < c) (q : 0 < d) :
    4*d < c * u⁻¹ ^ 2 := by
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : 0 < u^2)]
  apply lt_of_le_of_lt _ t
  gcongr

end ChargedWave

#print axioms ChargedWave.enough
#print axioms ChargedWave.inv_cut
#print axioms ChargedWave.lower_cut
