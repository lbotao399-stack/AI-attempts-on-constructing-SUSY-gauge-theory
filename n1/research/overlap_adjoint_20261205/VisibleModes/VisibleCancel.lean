import VisibleModes.VisibleDiagonal

/-! The tested correlation has a fixed margin after removal of
both deterministic singleton functionals on each pair. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {d : ℕ}

theorem visible_margin (w : (Fin d → Fin 3) → ℂ) (hw : ∀ u, ‖w u‖ ≤ 1)
    (hu : ∑ u, w u * conj (w u) = 1)
    (G : Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ) (z : ℂ) (E : ℝ)
    (he : ∀ i j, ‖G i j - (z • (1 : Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ)) i j‖ ≤ E) :
    ‖z‖ - (3:ℝ)^d * ((3:ℝ)^d * E) ≤ ‖visible_mix w G‖ := by
  have a := visible_uniform w hw (G - z • 1) E he
  have b : visible_mix w (G - z • 1) = visible_mix w G - visible_mix w (z • 1) := by
    simp only [visible_mix,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [b,visible_diagonal w hu,norm_sub_rev] at a
  exact sub_le_comm.mp ((norm_sub_norm_le z (visible_mix w G)).trans a)

theorem visible_cancel (p q : Fin d → Fin 3 → ℂ)
    (G : Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ) (z : ℂ) (E : ℝ)
    (he : ∀ i j, ‖G i j - (z • (1 : Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ)) i j‖ ≤ E)
    (hz : (3:ℝ)^d * ((3:ℝ)^d * E) ≤ ‖z‖/2) :
    ∃ v : Fin d → Fin 3 → ℂ, (∀ i, p i ⬝ᵥ v i = 0 ∧ q i ⬝ᵥ conjugated (v i) = 0) ∧
      (∀ i j, ‖v i j‖ ≤ 1) ∧
      (∀ u, ‖visible_choice v u‖ ≤ 1) ∧
      ‖z‖ / 2 ≤ ‖visible_mix (visible_choice v) G‖ := by
  choose v hv using fun i => visible_three (p i) (q i)
  have u := visible_choice_unit v (fun i => (hv i).2.2.1)
  have c := visible_choice_cap v (fun i => (hv i).2.2.2)
  refine ⟨v,fun i => ⟨(hv i).1,(hv i).2.1⟩,fun i => (hv i).2.2.2,c,?_⟩
  exact (show ‖z‖/2 ≤ ‖z‖ - (3:ℝ)^d * ((3:ℝ)^d * E) by linarith).trans
    (visible_margin _ c u G z E he)

#print axioms XuGap.visible_margin
#print axioms XuGap.visible_cancel
end XuGap
