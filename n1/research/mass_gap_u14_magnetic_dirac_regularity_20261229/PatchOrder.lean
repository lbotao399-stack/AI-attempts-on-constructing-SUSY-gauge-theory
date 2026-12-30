import WideThreshold

/-!
# The same starting depth works for all smaller magnetic and vacuum balls
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory


variable {n M : ℕ} {p : PatchChoice} {ρ D : ℝ}

theorem mesh_order (D : ℝ) (n : ℕ) {r : ℝ} (q : ρ ≤ r) :
    meshCost D ρ n ≤ meshCost D r n := by
  rw [mesh_split,mesh_split]
  have t := slope_positive
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q t.le) (Nat.cast_nonneg _)) _

theorem mesh_nonneg (d : 0 ≤ D) (t : 0 ≤ ρ) (n : ℕ) : 0 ≤ meshCost D ρ n := by
  have a := fine_nonneg
  have b := uniform_color.choose_spec.1
  have f := slope_positive
  rw [mesh_split]
  positivity

theorem fine_later {L : ℕ} (m : 0 < L) (u : L ≤ M) (a : fineTime p L n) :
    fineTime p M n := by
  have h : (M:ℝ)⁻¹ ≤ (L:ℝ)⁻¹ := by
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast m) (Nat.cast_le.mpr u)
  have z (C : ℝ) := mesh_order C n h
  have v (C : ℝ) := mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))
      (Nat.cast_nonneg (α:=ℝ) n)) C) (sq_nonneg (n:ℝ)⁻¹)
  obtain ⟨x,y,⟨st,_,pr,f⟩,g,i,j⟩ := a
  have d := flatPrice_pos
  have e := p.s.hD
  have r := mesh_nonneg (chart_positive p.s).le (show 0 ≤ (M:ℝ)⁻¹ by positivity) n
  have q := mesh_nonneg (chart_positive p.s).le (show 0 ≤ (L:ℝ)⁻¹ by positivity) n
  refine ⟨(v 0).trans x,(v _).trans y,
    ⟨st,mesh_nonneg le_rfl (by positivity) n,pr,?_⟩,g,i,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [z 0]) d.le) f
  rw [abs_of_nonneg (by positivity)] at j ⊢
  exact le_trans (by linarith only [z (chartPrice p.s)]) j

#print axioms XuGap.MagneticGrid.Regularity.mesh_order
#print axioms XuGap.MagneticGrid.Regularity.mesh_nonneg
#print axioms XuGap.MagneticGrid.Regularity.fine_later

end XuGap.MagneticGrid.Regularity
