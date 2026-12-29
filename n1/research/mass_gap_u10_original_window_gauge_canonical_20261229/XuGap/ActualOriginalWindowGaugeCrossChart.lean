import XuGap.ActualOriginalWindowGaugeRootPhysical
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
/-- Actual finite change between two coordinate rosters of equal
dimension. The explicit equivalence is merely relabeling Lebesgue
coordinates; the physical linear map is M. Its injectivity supplies
the nonzero common Jacobian, not an independent fitted density. -/
theorem actualWindowCrossChartRatio (e:ι≃κ) (M:Matrix ι κ ℝ)
    (hM:Function.Injective M.mulVec)
    (f g:(ι→ℝ)→ℝ) (hf:StronglyMeasurable f) (hg:StronglyMeasurable g):
    (∫ x:κ→ℝ,f (M.mulVec x))/(∫ x:κ→ℝ,g (M.mulVec x))=
      (∫ y:ι→ℝ,f y)/(∫ y:ι→ℝ,g y):=by
  let S:Matrix ι ι ℝ:=fun i j=>M i (e j)
  have hRead(x:ι→ℝ):S.mulVec x=M.mulVec (fun k=>x (e.symm k)):=by
    ext i
    unfold Matrix.mulVec dotProduct
    simpa [S] using e.sum_comp (fun k=>M i k*x (e.symm k))
  have hS:Function.Injective S.mulVec:=by
    intro x y hxy
    rw [hRead,hRead] at hxy
    have he:=hM hxy
    funext i
    simpa using congrFun he (e i)
  have hdet:S.det≠0:=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det S).mp (Matrix.mulVec_injective_iff_isUnit.mp hS))
  have hP:=volume_measurePreserving_piCongrLeft (fun _ :κ=>ℝ) e
  have hπ(y:ι→ℝ):(MeasurableEquiv.piCongrLeft (fun _ :κ=>ℝ) e) y=(fun k=>y (e.symm k)):=by
    funext k
    obtain ⟨j,rfl⟩:=e.surjective k
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  have hF:(∫ x:κ→ℝ,f (M.mulVec x))=∫ y:ι→ℝ,f (S.toLin' y):=by
    rw [←hP.integral_comp']
    congr 1
    funext y
    rw [Matrix.toLin'_apply,hRead]
    rw [hπ]
  have hG:(∫ x:κ→ℝ,g (M.mulVec x))=∫ y:ι→ℝ,g (S.toLin' y):=by
    rw [←hP.integral_comp']
    congr 1
    funext y
    rw [Matrix.toLin'_apply,hRead]
    rw [hπ]
  rw [hF,hG]
  exact originalCommonGaussianRatio944 S hdet f g hf hg
#print axioms actualWindowCrossChartRatio
end
end XuGap
