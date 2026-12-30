import MassLift.Volume

/-! Approximation of a prescribed plane by genuine microscopic translations. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def micro (tr : Trajectory) (N : ℕ) (q : Fin 4 → ℤ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun j => tr.a N * q j

def snap (tr : Trajectory) (N : ℕ) (v : E4) : Fin 4 → ℤ :=
  fun j => ⌊v j / tr.a N⌋

def remainderAt (tr : Trajectory) (N : ℕ) (v : E4) : E4 :=
  v - micro tr N (snap tr N v)

theorem tiny_remainder (tr : Trajectory) (N : ℕ) (v : E4) :
    ‖remainderAt tr N v‖ ≤ 2 * tr.a N := by
  have ha := tr.a_pos N
  have h (j : Fin 4) : ‖remainderAt tr N v j‖ ≤ tr.a N := by
    have h1 := (le_div_iff₀ ha).mp (Int.floor_le (v j / tr.a N))
    have h2 := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (v j / tr.a N))
    change ‖v j - tr.a N * (⌊v j / tr.a N⌋ : ℝ)‖ ≤ tr.a N
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _j : Fin 4, (tr.a N)^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h j) _
    _ = _ := by simp; ring

theorem vanish_shift (tr : Trajectory) (v : E4) :
    Tendsto (fun N => ‖remainderAt tr N v‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun N => 2 * tr.a N) atTop (𝓝 0) by simpa using tr.a_lim.const_mul 2)
    (fun _ => norm_nonneg _) (fun N => tiny_remainder tr N v)

theorem shift_join (tr : Trajectory) (N : ℕ) (v : E4) (w : Word) :
    (w.map (shiftM (remainderAt tr N v))).map (shiftM (micro tr N (snap tr N v))) =
      w.map (shiftM v) := by
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  refine Prod.ext ?_ ?_
  · rfl
  ext x
  change p.2 (x - micro tr N (snap tr N v) - remainderAt tr N v) = p.2 (x-v)
  rw [remainderAt, sub_sub_sub_cancel_right]

def plane (D : Notes tr) (μ : Fin 4) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun j => if j = μ then D.a₀ / 2 else 0

#print axioms MassLift.micro
#print axioms MassLift.snap
#print axioms MassLift.remainderAt
#print axioms MassLift.tiny_remainder
#print axioms MassLift.vanish_shift
#print axioms MassLift.shift_join
#print axioms MassLift.plane

end MassLift
end
