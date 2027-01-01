import ChargeLimit.ReachBox
import ChargeLimit.ReachCore
import ChargeLimit.GreenLeast

/-! The action Hessian acting on one coordinate is an exact sum over its six incident plaquettes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}
variable {a b : Coarse N}
open Chart (hessian action here)
variable (L : Bounds c)

include L in
lemma six (X : Chart.Field N) (y : Index N) :
    hessian (action c 0) 0 X (unit y) =
      ∑ f ∈ Force.incident y.1, hessian (Chart.atom c) (Chart.window f 0 0)
        (here f X) (here f (unit y)) := by
  rw [(L.ready L.zero_le L.origin).second]
  symm
  apply Finset.sum_subset (fun _ hf => Force.on_face hf)
  intro f hf hn
  have hv : ¬ visits f y.1 := fun h =>
    hn (Force.hit_iff.mpr ⟨(Finset.mem_filter.mp hf).2,h⟩)
  rw [Chart.outside _ hv,map_zero]

lemma action_bound (g : Core q K) (a : Damped q K x X) (y : Index N) :
    |hessian (action c 0) 0 X (unit y)| ≤
      6 * (L.B * (K/q)) * q ^ steps x y := by
  have hq := g.pos
  have hK := g.scale
  have hB := L.B_pos
  rw [six L]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let u := L.B * (K/q * q ^ steps x y)
  refine (Finset.sum_le_card_nsmul _ _ u ?_).trans ?_
  · intro f hf
    apply (L.cap (Chart.window_le f L.zero_le L.origin) _ _).trans
    rw [Chart.here_norm,Chart.here_norm]
    refine (mul_le_of_le_one_right (mul_nonneg hB.le (norm_nonneg _))
      ((Chart.read_le _ _).trans (Chart.unit_norm _))).trans ?_
    exact mul_le_mul_of_nonneg_left (a.read hq g.lt hK.le (Force.hit_iff.mp hf).2) hB.le
  · rw [Force.six_faces,nsmul_eq_mul,Nat.cast_ofNat]
    unfold u
    exact le_of_eq (by ring)

end ChargeLimit.LocalResponse
