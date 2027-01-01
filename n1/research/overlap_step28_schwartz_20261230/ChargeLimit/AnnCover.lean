import ChargeLimit.AnnCells

/-! Coverage by AP cells up to radius one quarter of the period. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

lemma balanced (n : 4 ≤ N.val) (y : ℝ) (hy : |y| ≤ (N.val:ℝ)/4) :
    label (⌊y⌋ : ZMod N.val) = ⌊y⌋ := by
  have hn : (4:ℝ) ≤ N.val := by exact_mod_cast n
  have hh := Propagator.level_range (⌊y⌋ : ZMod N.val)
  unfold Propagator.level at hh
  have hq : (-(N.val:ℝ) : ℝ) < ⌊y⌋ - (label (⌊y⌋ : ZMod N.val) : ℝ) ∧
      (⌊y⌋ : ℝ) - label (⌊y⌋ : ZMod N.val) < N.val := by
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y]
  have hk : -(N.val:ℤ) < ⌊y⌋ - label (⌊y⌋ : ZMod N.val) ∧
      ⌊y⌋ - label (⌊y⌋ : ZMod N.val) < N.val := by exact_mod_cast hq
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N.val).mp
    (Propagator.label_mod (⌊y⌋ : ZMod N.val))
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

lemma covered (n : 4 ≤ N.val) (hx : ‖x‖ ≤ (N.val:ℝ)/4) : x ∈ boxes N := by
  refine mem_iUnion.mpr ⟨fun i => (⌊x i⌋ : ZMod N.val),?_⟩
  intro i _
  have hh : |x i| ≤ (N.val:ℝ)/4 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx
  change x i ∈ Ico (label (⌊x i⌋ : ZMod N.val) : ℝ) _
  simp only [balanced n _ hh]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

end ChargeLimit.Annulus
