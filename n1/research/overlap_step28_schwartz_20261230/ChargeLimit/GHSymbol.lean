import ChargeLimit.GHPhases

/-! The relative free determinant of a shifted Fourier block, and smooth logarithms throughout the safe chart. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open Complex (I)
open RealWave (R W G Q link corners energy)
variable {p q : Fin 4} {x y : ℂ}
variable {A : Type} [Fintype A] [DecidableEq A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
  {D : E → Mat A A}

def price (c : Root) (i : Fin 4) (r h : ℝ) (u : Space) :=
  Real.log ‖((vector (charge c) i).base r h u).det‖ / 2 -
    Real.log ‖((ghost (charge c) i).base r h u).det‖

def profile (i : Fin 4) (r h : ℝ) (u : Space) (s : ℝ) :=
  ∑ c, (price c i r h (shift c i s u) - price c i r h u)

lemma free_ne (c : Root) (i : Fin 4) (hu : Safe r h u) :
    ((vector (charge c) i).base r h u).det ≠ 0 ∧
    ((ghost (charge c) i).base r h u).det ≠ 0 := by
  constructor
  · rw [vector_flat]
    exact Matrix.det_ne_zero_of_right_inverse (vector_inverse hu)
  exact Matrix.det_ne_zero_of_right_inverse (scalar_inverse _ _ hu)

lemma logarithm (hf : Smooth D e) (hn : (D e).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Real.log ‖(D y).det‖) e := by
  have ht : ContDiffAt ℝ ∞ (fun y => (D y).det) e := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hf (σ i) i)
  exact (ht.norm ℂ hn).log (norm_ne_zero_iff.mpr hn)

lemma price_s (c : Root) (i : Fin 4) {r h : E → ℝ} {u : E → Space}
    (hr : ContDiffAt ℝ ∞ r e) (hh : ContDiffAt ℝ ∞ h e) (hu : ContDiffAt ℝ ∞ u e)
    (hs : Safe (r e) (h e) (u e)) :
    ContDiffAt ℝ ∞ (fun y => price c i (r y) (h y) (u y)) e := by
  have hy : Point e r h u (fun _ => 0) (r e) (h e) (u e) :=
    ⟨hr,hh,hu,contDiffAt_const,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b⟩ := free_ne c i hs
  exact ((logarithm ((works_vector _ _ hs).all hy).1 a).div_const 2).sub
    (logarithm ((works_ghost ..).all hy).1 b)

end ChargeLimit.VectorLoop.Holonomy
