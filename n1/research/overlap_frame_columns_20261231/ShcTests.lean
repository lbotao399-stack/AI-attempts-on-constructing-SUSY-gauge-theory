import ShcMatrix

/-!
# Equivalence of the matrix test with moving subspaces along arbitrary scales
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {K : ℕ → Submodule ℂ V} {L : ℕ → Submodule ℂ W} {D : ℕ → Submodule ℂ H}
    {B : V →ₗ[ℂ] W →ₗ[ℂ] H}

theorem along_of_tests (f : Vanishing K L D B) : Along K L D B := by
  intro σ x y v w hs hx hy a b
  have e := entry_limit (A := fun i => discrepancy (K i) (L i) (D i) B)
    (B := 0) f hs a b
  simp only [discrepancy_apply,proj_fixed (hx _),proj_fixed (hy _),
    LinearMap.zero_apply] at e
  refine ⟨fun i => proj (D (σ i)) (B (x i) (y i)),fun i => proj_mem _ _,?_⟩
  simpa only [sub_sub_cancel,sub_zero] using (bilinear_limit B a b).sub e

theorem proj_subseq (A : ℕ → Submodule ℂ V) (v : V) :
    ∃ (y : V) (τ : ℕ → ℕ), StrictMono τ ∧
      Tendsto (fun i => proj (A (τ i)) v) atTop (𝓝 y) := by
  obtain ⟨y,_,τ,h,t⟩ := (isCompact_closedBall (0 : V) ‖v‖).tendsto_subseq
    (x := fun i => proj (A i) v) fun i => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact proj_norm _ _
  exact ⟨y,τ,h,t⟩

theorem tests_of_along (f : Along K L D B) : Vanishing K L D B := by
  intro j k
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨v,p,hp,a⟩ := proj_subseq (K ∘ σ) (basis V j)
  obtain ⟨w,q,hq,b⟩ := proj_subseq (L ∘ σ ∘ p) (basis W k)
  let u := σ ∘ p ∘ q
  have t : Tendsto u atTop atTop := hσ.comp (hp.tendsto_atTop.comp hq.tendsto_atTop)
  let x := fun i => proj (K (u i)) (basis V j)
  let y := fun i => proj (L (u i)) (basis W k)
  have r : Tendsto x atTop (𝓝 v) := a.comp hq.tendsto_atTop
  have s : Tendsto y atTop (𝓝 w) := b
  obtain ⟨z,d,h⟩ := f u x y v w t (fun _ => proj_mem _ _) (fun _ => proj_mem _ _) r s
  exact ⟨p ∘ q,project_limit (D ∘ u) (bilinear_limit B r s) h d⟩

theorem matrix_iff : Vanishing K L D B ↔ Along K L D B :=
  ⟨along_of_tests,tests_of_along⟩

#print axioms FrameRotation.along_of_tests
#print axioms FrameRotation.proj_subseq
#print axioms FrameRotation.tests_of_along
#print axioms FrameRotation.matrix_iff
end FrameRotation
