import ChargeLimit.FlatCost.Budget
import ChargeLimit.TurnPrice
import ChargeLimit.TurnWilson

/-! Sparse forward and reverse transport estimates. The backward shift keeps exactly the same length even on a torus of one or two sites. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}
open ComplexLink (Small place shift mark mark_norm Color spin)
open Relative (core)
open Force (chord)
variable {V : GaugeField N} {i : Fin 4} {W : Paper.Lattice N → Color}
  {u : Paper.Lattice N → ℝ}

lemma place_cost (h : Small W u) (f : Paper.Lattice N → Paper.Lattice N) (cut : Paper.Lattice N)
    (hu : ∑ x, u x ^ 2 ≤ (r:ℝ)^2) : Budget cut r (place f W) 600 := by
  have hg := (h.load f).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  refine ⟨by norm_num,?_,?_,?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [ComplexLink.size_load (place f W),hg,sq_nonneg (r:ℝ)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [Propagator.weighted_square (place f W) cut,hg,sq_nonneg (r:ℝ)]
  intro X Y hx hy
  refine (Propagator.color_trace _ hx hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith only [h.color f,hu,sq_nonneg (r:ℝ)]

lemma two_ways (h : Small W u) (f : Equiv.Perm (Paper.Lattice N)) (cut : Paper.Lattice N)
    (hu : ∑ x, u x ^ 2 ≤ (r:ℝ)^2) :
    Budget cut r (place f W) 600 ∧ Budget cut r (place f W)ᵀ 600 := by
  have he : (place f W)ᵀ = place f.symm (fun x => (W (f.symm x))ᵀ) := by
    ext p q
    simp only [place,Matrix.transpose_apply,Matrix.of_apply,Equiv.symm_apply_eq]
    by_cases hx : f q.1 = p.1
    · rw [← hx,Equiv.symm_apply_apply]
      simp [eq_comm]
    simp [hx,Ne.symm hx]
  rw [he]
  exact ⟨place_cost h _ cut hu,place_cost (h.back f) _ cut
    ((Equiv.sum_comp f.symm (fun x => u x ^ 2)).le.trans hu)⟩

end ChargeLimit.FlatCost
