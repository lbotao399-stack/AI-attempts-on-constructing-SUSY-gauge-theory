import GthTop

/-!
# A finite family of scalar growth estimates gives a uniform operator bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {ι V W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem fixed_growth [AddCommGroup V] [Module ℂ V] (b : Basis ι ℂ V)
    (f : ℕ → V →ₗ[ℂ] W) (w : ℕ → ℝ)
    (h : ∀ j, ∃ C : ℝ, ∀ i, ‖f i (b j)‖ ≤ C * w i) (x : V) :
    ∃ C : ℝ, ∀ i, ‖f i x‖ ≤ C * w i := by
  choose C hC using h
  refine ⟨∑ j, ‖b.repr x j‖ * C j,fun i => ?_⟩
  have a := congrArg (f i) (b.sum_repr x)
  simp only [map_sum,map_smul] at a
  rw [← a,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j i) (norm_nonneg _)

theorem uniform_growth [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (b : Basis ι ℂ V) (f : ℕ → V →ₗ[ℂ] W) (w : ℕ → ℝ)
    (h : ∀ j, ∃ C : ℝ, ∀ i, ‖f i (b j)‖ ≤ C * w i) :
    ∃ C : ℝ, ∀ i x, ‖f i x‖ ≤ C * w i * ‖x‖ := by
  choose C hC using h
  let L := fun j => (b.coord j).toContinuousLinearMap
  refine ⟨∑ j, ‖L j‖ * C j,fun i x => ?_⟩
  have a := congrArg (f i) (b.sum_repr x)
  simp only [map_sum,map_smul] at a
  rw [← a,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  calc
    _ ≤ (‖L j‖ * ‖x‖) * (C j * w i) :=
      mul_le_mul ((L j).le_opNorm x) (hC j i) (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms FrameRotation.fixed_growth
#print axioms FrameRotation.uniform_growth
end FrameRotation
