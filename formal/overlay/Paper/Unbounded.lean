import Paper.SourceContinuity
import Paper.FlatPath
import Paper.FlatTest

/-! # The source bound fails on positive measure, even away from zeros

Work at fixed finite volume. In any neighborhood of the flat field
the vacuum is nonzero on some open set. On a smaller open set the
absolute normalized coefficient exceeds a prescribed number. -/

namespace Paper.FlatMode
open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

lemma nearby {S : Set (GaugeField N)} (h : S ∈ 𝓝 (links cut)) :
    ∃ V ∈ interior S, berezinOn (gaussianOn (onSpin chargeConj * overlap cut V)) ≠ 0 := by
  let f := fun t : ℝ => torus cut (arc 2 (Real.pi/2-t))
  have eq : f 0 = links cut := by simp only [f,sub_zero]; rfl
  have c : Continuous f := (torus_continuous cut).comp
    ((arc_continuous 2).comp (continuous_const.sub continuous_id))
  have t : Tendsto f (𝓝[>] 0) (𝓝 (links cut)) := by
    rw [← eq]
    exact tendsto_nhdsWithin_of_tendsto_nhds c.continuousAt
  have n : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ∈ interior S :=
    t.eventually (interior_mem_nhds.mpr h)
  have i : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
  obtain ⟨r,hr,lo,hi⟩ := (n.and i).exists
  exact ⟨f r,hr,approach cut lo hi⟩

/-- An arbitrary continuous mark factor B is permitted in the numerator.
It suffices that its integral on the flat fibre is positive. -/
theorem unbounded (w : Weight N) (p : 0 < Retained.density w (links cut))
    (X : Grassmann N)
    (nz : berezinOn (gaussianOn (onSpin chargeConj * overlap cut (links cut)) * X) ≠ 0)
    (B : GaugeField N → ℝ) (b : ContinuousAt B (links cut)) (hb : 0<B (links cut))
    (C : ℝ) {S : Set (GaugeField N)} (s : S ∈ 𝓝 (links cut)) :
    0 < gaugeMeasure N {V | V ∈ S ∧ 0 < Retained.density w V ∧
      berezinOn (gaussianOn (onSpin chargeConj * overlap cut V)) ≠ 0 ∧
      C * Retained.density w V * ‖berezinOn (gaussianOn (onSpin chargeConj * overlap cut V))‖ <
        B V * ‖berezinOn (gaussianOn (onSpin chargeConj * overlap cut V) * X)‖} := by
  let v (V : GaugeField N) := berezinOn (gaussianOn (onSpin chargeConj * overlap cut V))
  let f (V : GaugeField N) := berezinOn (gaussianOn (onSpin chargeConj * overlap cut V) * X)
  have cv {V} (h : 0 < Retained.density w V) : ContinuousAt v V := by
    simpa only [mul_one] using Berezin.on_fibre cut w 1 h
  have cf : ContinuousAt f (links cut) := Berezin.on_fibre cut w X p
  have vz : v (links cut) = 0 := (vacuum cut (Fintype.equivFin (Component N)).symm).1
  have t : C * Retained.density w (links cut) * ‖v (links cut)‖ <
      B (links cut) * ‖f (links cut)‖ := by
    rw [vz,norm_zero,mul_zero]
    exact mul_pos hb (norm_pos_iff.mpr nz)
  let G := {V | V ∈ S ∧ 0 < Retained.density w V ∧
      C * Retained.density w V * ‖v V‖ < B V * ‖f V‖}
  have hg : G ∈ 𝓝 (links cut) := by
    have hd := (Retained.continuous w).continuousAt (x:=links cut)
    have h1 := continuousAt_const.eventually_lt hd p
    have h2 := (((continuousAt_const (y:=C)).fun_mul hd).fun_mul (cv p).norm).eventually_lt
      (b.fun_mul cf.norm) t
    exact inter_mem s (inter_mem h1 h2)
  obtain ⟨V,hV,z⟩ := nearby cut hg
  have d := (interior_subset hV).2.1
  apply Measure.measure_pos_of_mem_nhds _ (x:=V)
  filter_upwards [mem_interior_iff_mem_nhds.mp hV,(cv d).eventually_ne z] with W g u
  exact ⟨g.1,g.2.1,u,g.2.2⟩

end
end Paper.FlatMode
