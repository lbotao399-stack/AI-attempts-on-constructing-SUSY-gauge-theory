import Su2Fine.Strip

/-! The exact four directional costs of moving the appended edge to its position in the prescribed increasing-coordinate path. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem segment_one (a : Fin 3) : segment 1 (fun i => (a,i,0,0)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i j ν h
  fin_cases ν <;> first | rfl | exact (h rfl).elim

theorem segment_two (a b : Fin 3) : segment 2 (fun i => (a,b,i,0)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i j ν h
  fin_cases ν <;> first | rfl | exact (h rfl).elim

theorem segment_three (a b c : Fin 3) : segment 3 (fun i => (a,b,c,i)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i j ν h
  fin_cases ν <;> first | rfl | exact (h rfl).elim

def error (μ : Fin 4) : ℝ := ![6/60,4/60,2/60,0] μ

theorem error_square : ∑ μ, error μ ^ 2 ≤ (1/64:ℝ) := by
  rw [Fin.sum_univ_four]
  change (6/60:ℝ)^2 + (4/60)^2 + (2/60)^2 + 0^2 ≤ 1/64
  norm_num

theorem tree_error [NeZero n] {β : ℝ} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (x : Site n)
    (μ : Fin 4) (u : Site 3) (hu : coord u μ ≠ 2) :
    defect U x μ u (tree U x u) (tree U x (advance u μ)) ≤ error μ := by
  rcases u with ⟨a,b,c,d⟩
  let A := leg U x 0 (fun i => (i,0,0,0)) a
  let B := leg U x 1 (fun i => (a,i,0,0)) b
  let C := leg U x 2 (fun i => (a,b,i,0)) c
  fin_cases μ
  · change a ≠ 2 at hu
    have h₀ := on_leg U x 0 (fun i => (i,0,0,0)) 1 a hu
    rw [one_mul,one_mul] at h₀
    have h₁ := strip h x (show (0:Fin 4)<1 by decide) _ (segment_one a) hu b h₀
    have h₂ := strip h x (show (0:Fin 4)<2 by decide) _ (segment_two a b) hu c h₁
    have h₃ := strip h x (show (0:Fin 4)<3 by decide) _ (segment_three a b c) hu d h₂
    exact h₃.trans (show _ ≤ (6/60:ℝ) by norm_num)
  · change b ≠ 2 at hu
    have h₁ := on_leg U x 1 (fun i => (a,i,0,0)) A b hu
    have h₂ := strip h x (show (1:Fin 4)<2 by decide) _ (segment_two a b) hu c h₁
    have h₃ := strip h x (show (1:Fin 4)<3 by decide) _ (segment_three a b c) hu d h₂
    exact h₃.trans (show _ ≤ (4/60:ℝ) by norm_num)
  · change c ≠ 2 at hu
    have h₂ := on_leg U x 2 (fun i => (a,b,i,0)) (A*B) c hu
    have h₃ := strip h x (show (2:Fin 4)<3 by decide) _ (segment_three a b c) hu d h₂
    exact h₃.trans (show _ ≤ (2/60:ℝ) by norm_num)
  · exact on_leg U x 3 (fun i => (a,b,c,i)) (A*B*C) d hu

end XuGap.Su2Construction.Fine
end
