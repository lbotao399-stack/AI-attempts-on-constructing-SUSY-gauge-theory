import ChargeLimit.Plaquettes.Frame

/-! The change of axes transports both shapes and the literal Wilson action. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma place_step (σ : Equiv.Perm (Fin 4)) (x z : Paper.Lattice N) (i : Fin 4) :
    place σ z (x + unitStep i) = place σ z x + unitStep (σ i) := by
  funext j
  change (x (σ.symm j) + (unitStep (N:=N) i) (σ.symm j)) + z j =
    (x (σ.symm j) + z j) + (unitStep (N:=N) (σ i)) j
  by_cases h : j = σ i
  · subst j
    rw [Equiv.symm_apply_apply,step_self,step_self,add_right_comm]
  have he : σ.symm j ≠ i := fun e => h (σ.symm_apply_eq.mp e)
  rw [step_other he.symm,step_other (Ne.symm h),add_zero,add_zero]

lemma frame_loop (σ : Equiv.Perm (Fin 4)) (z : Paper.Lattice N) (V : GaugeField N)
    (x : Paper.Lattice N) (i j : Fin 4) :
    plaquette (frame σ z V) x i j = plaquette V (place σ z x) (σ i) (σ j) := by
  simp only [plaquette,frame,place_step]

lemma frame_polygon (b : Bool) (σ : Equiv.Perm (Fin 4)) (z : Paper.Lattice N)
    (V : GaugeField N) (x : Paper.Lattice N) (i j : Fin 4) :
    polygon b (frame σ z V) x i j = polygon b V (place σ z x) (σ i) (σ j) := by
  simp only [polygon,doubled,side,twice,next,frame,place_step,plaquette]

lemma frame_action (σ : Equiv.Perm (Fin 4)) (z : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    action (frame σ z U) = action U := by
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← Tree.wilson,← Tree.wilson,← Forest.actual,← Forest.actual]
  change (∑ i, ∑ j, ∑ x, chord (plaquette (frame σ z U) x i j)^2) =
    ∑ i, ∑ j, ∑ x, chord (plaquette U x i j)^2
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j =>
    Fintype.sum_equiv (place σ z) _ _ fun x => ?_
  rw [frame_loop]

end ChargeLimit.Plaquettes
