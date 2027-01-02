import TargetThinGluino.Clipping

/-! Measurability on the whole gauge space. The only spectral argument uses eventual equality separately at each input matrix. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open Filter Topology

attribute [local instance] YM.CF.opCStarAlgebra

theorem clipped_measurable (H : Links N → FieldOp N) (h : Continuous H)
    (f : ℝ → ℝ) (hf : Continuous f) (p : FieldOp N → ℂ) (hp : Continuous p) :
    Measurable (fun U => p (cfc f (H U))) := by
  classical
  let S := {U | IsSelfAdjoint (H U)}
  have hs : IsClosed S := isClosed_eq h.star h
  have a : ContinuousOn (fun U => cfc f (H U)) S :=
    ContinuousOn.cfc_of_mem_nhdsSet f (s := Set.univ) Filter.univ_mem
      h.continuousOn (fun _ hu => hu) hf.continuousOn
  have ap : ContinuousOn (fun U => p (cfc f (H U))) S :=
    hp.comp_continuousOn a
  have e : (fun U => p (cfc f (H U))) =
      S.piecewise (fun U => p (cfc f (H U))) (fun _ => p 0) := by
    funext U
    by_cases hu : U ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hu]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hu, cfc_apply_of_not_predicate (p := IsSelfAdjoint) (f := f) (H U) hu]
  rw [e]
  exact ap.measurable_piecewise continuousOn_const hs.measurableSet

theorem sign_measurable (H : Links N → FieldOp N) (h : Continuous H)
    (p : FieldOp N → ℂ) (hp : Continuous p) :
    Measurable (fun U => p (cfc Real.sign (H U))) := by
  refine measurable_of_tendsto_metrizable
    (fun m => clipped_measurable H h (clip m) (clip_continuous m) p hp) ?_
  refine tendsto_pi_nhds.mpr fun U => ?_
  exact tendsto_const_nhds.congr' ((clipped (H U)).mono fun _ e => (congrArg p e).symm)

theorem dirac_measurable (i j : Component N) : Measurable (fun U => dirac U i j) := by
  refine sign_measurable (fun U => hermitianWilson (opposite N) (fermionLinks U))
    ((hermitian_continuous _).comp links_continuous)
    (fun A : FieldOp N => ((1/2:ℝ) • (1 + onSpin gammaFive * A) : FieldOp N) i j) ?_
  have a : Continuous (fun A : FieldOp N => ((1/2:ℝ) • (1 + onSpin gammaFive * A) : FieldOp N)) :=
    by fun_prop
  exact a.matrix_elem i j

end
end TargetThinGluino

#print axioms TargetThinGluino.clipped_measurable
#print axioms TargetThinGluino.sign_measurable
#print axioms TargetThinGluino.dirac_measurable
