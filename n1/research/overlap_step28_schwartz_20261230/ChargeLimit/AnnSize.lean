import ChargeLimit.AnnCells

/-! Mesh centers never vanish, and every point of a cell is within distance one. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

lemma center_eq (k : Lattice N) (i : Fin 4) :
    index k i = Propagator.level (k i)/2 := by
  change (label _ : ℝ) + 1/2 = _
  rw [Propagator.level]
  ring

lemma center_bounds (k : Lattice N) (i : Fin 4) :
    1/2 ≤ |index k i| ∧ |index k i| ≤ (N.val:ℝ)/2 := by
  rw [center_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : (1:ℝ) ≤ Propagator.depth (k i) := by exact_mod_cast Propagator.depth_pos (k i)
  have hh := Propagator.level_range (k i)
  constructor
  · gcongr
    exact hp.trans (Propagator.depth_le _)
  gcongr
  exact abs_le.mpr ⟨hh.1.le,hh.2⟩

lemma range (k : Lattice N) : 1 ≤ ‖index k‖ ∧ ‖index k‖ ≤ (N.val:ℝ) := by
  have hu : (1:ℝ) ≤ ‖index k‖ ^ 2 := calc
    1 = ∑ _ : Fin 4, (1/2:ℝ)^2 := by norm_num
    _ ≤ ∑ i, index k i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs (index k i)]
      exact pow_le_pow_left₀ (by norm_num) (center_bounds k i).1 2
    _ = _ := squares _
  have hv : ‖index k‖ ^ 2 ≤ (N.val:ℝ)^2 := calc
    _ = ∑ i, index k i ^ 2 := (squares _).symm
    _ ≤ ∑ _ : Fin 4, ((N.val:ℝ)/2)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (center_bounds k i).2 2
    _ = _ := by simp; ring
  constructor <;> nlinarith [norm_nonneg (index k),Nat.cast_nonneg (α:=ℝ) N.val]

lemma near (h : x ∈ cell k) : ‖x - index k‖ ≤ 1 := by
  have hp : ‖x - index k‖^2 ≤ 1 := calc
    _ = ∑ i, (x - index k) i^2 := (squares _).symm
    _ ≤ ∑ _ : Fin 4, (1/2:ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hh := inside h i
      change (x i - ((label (k i) : ℝ) + 1/2))^2 ≤ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    _ = 1 := by norm_num
  nlinarith [norm_nonneg (x-index k)]

end ChargeLimit.Annulus
