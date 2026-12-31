import ChargeLimit.CubeDistance

/-! The representative interval of valMinAbs contains every floor
needed in a ball strictly inside half the period. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}


def site (N : ℕ+) (a : ℝ) (y : Paper.Space) : Lattice N :=
  fun i => (⌊y i / a⌋ : ℤ)

lemma represent (ha : 0 < a) {y : Paper.Space}
    (h : 2*(‖y‖+a) < (N:ℝ)*a) (i : Fin 4) :
    (site N a y i).valMinAbs = ⌊y i / a⌋ := by
  have hc : |y i| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y i)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  have hl := (le_div_iff₀ ha).mp (Int.floor_le (y i / a))
  have hu := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (y i / a))
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl,?_,?_⟩
  · have he : -(N:ℝ) < (⌊y i / a⌋:ℝ)*2 := by
      apply lt_of_mul_lt_mul_right _ ha.le
      linarith
    exact_mod_cast he
  · have he : (⌊y i / a⌋:ℝ)*2 ≤ (N:ℝ) := by
      apply le_of_mul_le_mul_right _ ha
      linarith
    exact_mod_cast he

theorem cover (ha : 0 < a) {y : Points k} (h : 2*(‖y‖+a) < (N:ℝ)*a) :
    y ∈ cell a (sample a (fun j => site N a (y j))) := by
  refine mem_cell.mpr fun j => mem_box.mpr fun i => ?_
  have hu : 2*(‖y j‖+a) < (N:ℝ)*a :=
    lt_of_le_of_lt (by gcongr; exact norm_le_pi_norm y j) h
  change a * ((site N a (y j) i).valMinAbs : ℝ) ≤ y j i ∧
    y j i < a * ((site N a (y j) i).valMinAbs : ℝ) + a
  rw [represent ha hu]
  constructor <;> linarith [(le_div_iff₀ ha).mp (Int.floor_le (y j i/a)),
    (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (y j i/a))]

end ChargeLimit.Cubes
