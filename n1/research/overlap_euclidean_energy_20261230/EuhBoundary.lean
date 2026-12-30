import FoEDense
import EuhClaim

/-!
# Continuity at the real boundary follows from strong convergence and uniform contraction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

variable {U : ℝ → T.H →L[ℂ] T.H}

def boundaryValue (T : Theory) (U : ℝ → T.H →L[ℂ] T.H) (w v : T.H) (z : ℂ) : ℂ :=
  if 0 < z.im then Kernel T U w v z else ⟪w,T.U.trans (z.re • axis) v⟫_ℂ

theorem fixed_limit (b : Continuation T U) (v : T.H) {z : ℂ} (h : z.im = 0) :
    Tendsto (fun x : ℂ => if 0 < x.im then U x.im v else v) (𝓝 z) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,p,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Metric.tendsto_nhds.mp (b.boundary v)) ε e)
  filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds
    (show z.im < δ by rw [h];exact p))] with x hx
  split_ifs with hn
  · exact k ⟨hn,hx⟩
  · simpa using e

theorem boundary_cont (b : Continuation T U) (w v : T.H) : Continuous (boundaryValue T U w v) := by
  let f : ℂ → T.H := fun x => T.U.trans (x.re • axis) v
  have a : Continuous f := (T.U.trans_continuous v).comp (continuous_re.smul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases lt_trichotomy 0 z.im with h|h|h
  · apply ((EuclideanEnergy.interior b w v).differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds h)).continuousAt.congr
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with x hx
    exact (if_pos hx).symm
  · have l := fixed_limit b (f z) h.symm
    let F : ℂ → T.H := fun x => if 0 < x.im then U x.im (f x) else f x
    have k : Tendsto F (𝓝 z) (𝓝 (f z)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε e
      have p := half_pos e
      filter_upwards [Metric.tendsto_nhds.mp (a.tendsto z) _ p,Metric.tendsto_nhds.mp l _ p] with x hx hy
      by_cases q : 0 < x.im
      · rw [if_pos q] at hy
        rw [show F x = U x.im (f x) by simp [F,q]]
        refine lt_of_le_of_lt (dist_triangle _ (U x.im (f z)) _) ?_
        have r : dist (U x.im (f x)) (U x.im (f z)) ≤ dist (f x) (f z) := by
          rw [dist_eq_norm,dist_eq_norm,← map_sub]
          exact b.contraction _ q _
        exact (add_lt_add (r.trans_lt hx) hy).trans_eq (add_halves _)
      · simpa [F,q] using hx.trans (half_lt_self e)
    have m : Tendsto (fun x => ⟪w,F x⟫_ℂ) (𝓝 z) (𝓝 ⟪w,f z⟫_ℂ) := tendsto_const_nhds.inner k
    have eq : boundaryValue T U w v = fun x => ⟪w,F x⟫_ℂ := by
      funext x
      simp only [boundaryValue,Kernel,F,f]
      split <;> rfl
    rw [eq]
    simpa only [ContinuousAt,F,h.symm,lt_self_iff_false,↓reduceIte] using m
  · apply (show ContinuousAt (fun x => ⟪w,f x⟫_ℂ) z from
      (continuous_const.inner a).continuousAt).congr
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with x hx
    exact (if_neg (not_lt_of_ge (le_of_lt hx))).symm

#print axioms EuclideanHeat.boundaryValue
#print axioms EuclideanHeat.fixed_limit
#print axioms EuclideanHeat.boundary_cont
end EuclideanHeat
