import AftRot

/-!
# Convergence on a fixed basis controls moving inputs along all subsequences
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem basis_limit {A : ℕ → V →ₗ[ℂ] W} {B : V →ₗ[ℂ] W}
    (h : ∀ j, Tendsto (fun i => A i (basis V j)) atTop (𝓝 (B (basis V j))))
    {σ : ℕ → ℕ} (t : Tendsto σ atTop atTop) {x : ℕ → V} {v : V}
    (f : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun i => A (σ i) (x i)) atTop (𝓝 (B v)) := by
  let b := basis V
  have e (L : V →ₗ[ℂ] W) (w : V) : L w = ∑ j, b.coord j w • L (b j) := by
    have a := congrArg L (b.sum_repr w)
    simp only [map_sum,map_smul] at a
    exact a.symm
  rw [e B v]
  have d : (fun i => A (σ i) (x i)) =
      fun i => ∑ j, b.coord j (x i) • A (σ i) (b j) := funext fun i => e _ _
  rw [d]
  refine tendsto_finset_sum _ fun j _ => ?_
  exact (((b.coord j).continuous_of_finiteDimensional.tendsto v).comp f).smul
    ((h j).comp t)

theorem basis_mem {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L : V →ₗ[ℂ] H) (S : Submodule ℂ H) (h : ∀ j, L (basis V j) ∈ S) (x : V) :
    L x ∈ S := by
  have a := congrArg L ((basis V).sum_repr x)
  simp only [map_sum,map_smul] at a
  rw [← a]
  exact S.sum_mem fun j _ => S.smul_mem _ (h j)

#print axioms FrameRotation.basis_limit
#print axioms FrameRotation.basis_mem
end FrameRotation
