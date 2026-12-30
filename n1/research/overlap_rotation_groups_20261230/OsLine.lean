import OsGeneratorClaim

/-!
# A continuous subgroup induces a one-parameter unitary group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V : ℝ → H ≃ₗᵢ[ℂ] H} {f : ℝ → ℂ}

theorem flow_zero {G : Type} [Group G] [TopologicalSpace G] {k : ℝ → G}
    (p : Flow k) : k 0 = 1 := by
  have y := p.add 0 0
  rw [zero_add] at y
  exact mul_left_cancel (y.symm.trans (mul_one (k 0)).symm)

theorem line {G : Type} [Group G] [TopologicalSpace G] {k : ℝ → G}
    (p : Flow k) (W : G →* (H ≃ₗᵢ[ℂ] H)) (c : ∀ v, Continuous (fun g => W g v)) :
    Line (fun t => W (k t)) := by
  refine ⟨?_,?_,fun v => (c v).comp p.continuous⟩
  · intro v
    rw [flow_zero p,map_one]
    rfl
  · intro s t v
    rw [p.add,map_mul]
    rfl

theorem line_joint (p : Line V) : Continuous (fun x : ℝ × H => V x.1 x.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (fun t => (V t).isometry.lipschitz) p.strong

theorem derivative_translate (p : Line V) {v w : H}
    (a : HasDerivAt (fun t => V t v) w 0) (s : ℝ) :
    HasDerivAt (fun t => V t v) (V s w) s := by
  let A := (V s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have b := a.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  have d := A.hasFDerivAt.comp_hasDerivAt s b
  change HasDerivAt (fun t => V s (V (t-s) v)) (V s ((1:ℝ) • w)) s at d
  simpa only [← p.add,add_sub_cancel,one_smul] using d

#print axioms OsReflection.flow_zero
#print axioms OsReflection.line
#print axioms OsReflection.line_joint
#print axioms OsReflection.derivative_translate
end OsReflection
