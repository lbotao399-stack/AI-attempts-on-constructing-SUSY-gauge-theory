import Paper.Vary

/-! Differentiating two coordinate descriptions of the same germ. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def hess (F : X → Y) := fderiv ℝ (fderiv ℝ F) 0

theorem pull_at {F : X → Y} {A B : E →L[ℝ] X} {z : E}
    (ha : DifferentiableAt ℝ F (A z)) (hb : DifferentiableAt ℝ F (B z))
    (h : (F ∘ A) =ᶠ[𝓝 z] (F ∘ B)) (v : E) :
    fderiv ℝ F (A z) (A v) = fderiv ℝ F (B z) (B v) := by
  have p := ha.hasFDerivAt.comp z A.hasFDerivAt
  have q := hb.hasFDerivAt.comp z B.hasFDerivAt
  exact DFunLike.congr_fun (p.unique (q.congr_of_eventuallyEq h)) v

theorem pull_one {F : X → Y} {A B : E →L[ℝ] X}
    (hf : DifferentiableAt ℝ F 0) (h : (F ∘ A) =ᶠ[𝓝 0] (F ∘ B)) (v : E) :
    fderiv ℝ F 0 (A v) = fderiv ℝ F 0 (B v) := by
  simpa only [map_zero] using pull_at (by simpa) (by simpa) h v

theorem pull_two {F : X → Y} {A B : E →L[ℝ] X}
    (hf : ContDiffAt ℝ 2 F 0) (h : (F ∘ A) =ᶠ[𝓝 0] (F ∘ B)) (u v : E) :
    hess F (A u) (A v) = hess F (B u) (B v) := by
  have hn := hf.eventually (by norm_num)
  have near (L : E →L[ℝ] X) : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ F (L z) := by
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    exact (ht.eventually hn).mono fun _ h' => h'.differentiableAt (by norm_num)
  have he : (fun z => fderiv ℝ F (A z) (A v)) =ᶠ[𝓝 0] fun z => fderiv ℝ F (B z) (B v) := by
    filter_upwards [near A,near B,eventually_eventually_nhds.mpr h] with z ha hb hz
    exact pull_at ha hb hz v
  have d : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
  have get (L : E →L[ℝ] X) : HasFDerivAt (fun z => fderiv ℝ F (L z) (L v))
      ((ContinuousLinearMap.apply ℝ Y (L v)).comp ((hess F).comp L)) 0 := by
    have k : HasFDerivAt (fderiv ℝ F) (hess F) (L 0) := by
      rw [map_zero]; exact d.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ Y (L v)).hasFDerivAt.comp 0
      (k.comp 0 L.hasFDerivAt)
  exact DFunLike.congr_fun ((get A).unique ((get B).congr_of_eventuallyEq he)) u

end
end TargetLocalWard

#print axioms TargetLocalWard.hess
#print axioms TargetLocalWard.pull_at
#print axioms TargetLocalWard.pull_one
#print axioms TargetLocalWard.pull_two
