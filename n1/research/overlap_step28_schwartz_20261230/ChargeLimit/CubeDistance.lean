import ChargeLimit.CubeMeasure

/-! On the four-dimensional lattice each point is within twice
the spacing of the sample. The joint norm is a maximum. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

lemma mem_box {y p : Paper.Space} :
    y ∈ box a p ↔ ∀ i, p i ≤ y i ∧ y i < p i + a := by
  simp only [box,mem_preimage,Set.mem_pi,mem_univ,forall_const,mem_Ico]

lemma mem_cell {y p : Points k} : y ∈ cell a p ↔ ∀ j, y j ∈ box a (p j) := by
  simp only [cell,Set.mem_pi,mem_univ,forall_const]

lemma box_dist (ha : 0 < a) {y p : Paper.Space} (hy : y ∈ box a p) :
    dist y p ≤ 2*a := by
  rw [dist_eq_norm,PiLp.norm_eq_of_L2,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h (i : Fin 4) : ‖(y-p) i‖ ≤ a := by
    have he := mem_box.mp hy i
    change ‖y i - p i‖ ≤ a
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he.1)]
    linarith [he.2]
  calc
    _ ≤ ∑ _ : Fin 4, a^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp; ring

lemma cell_dist (ha : 0 < a) {y p : Points k} (hy : y ∈ cell a p) :
    dist y p ≤ 2*a := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  exact (dist_eq_norm (y j) (p j)) ▸ box_dist ha (mem_cell.mp hy j)

lemma boxed_floor (ha : 0 < a) {y : Paper.Space} {x : Lattice N}
    (hy : y ∈ box a (position a x)) (i : Fin 4) :
    ⌊y i / a⌋ = (x i).valMinAbs := by
  have hx : a * ((x i).valMinAbs : ℝ) ≤ y i ∧
      y i < a * ((x i).valMinAbs : ℝ) + a := mem_box.mp hy i
  apply Int.floor_eq_iff.mpr
  rw [le_div_iff₀ ha,div_lt_iff₀ ha]
  constructor <;> linarith [hx.1,hx.2]

def sample (a : ℝ) (x : Fin k → Lattice N) : Points k :=
  fun j => position a (x j)

theorem unique (ha : 0 < a) {x z : Fin k → Lattice N} {y : Points k}
    (hx : y ∈ cell a (sample a x)) (hz : y ∈ cell a (sample a z)) : x = z := by
  funext j i
  have h := (boxed_floor ha (mem_cell.mp hx j) i).symm.trans
    (boxed_floor ha (mem_cell.mp hz j) i)
  rw [← ZMod.coe_valMinAbs (x j i),h,ZMod.coe_valMinAbs]

end ChargeLimit.Cubes
