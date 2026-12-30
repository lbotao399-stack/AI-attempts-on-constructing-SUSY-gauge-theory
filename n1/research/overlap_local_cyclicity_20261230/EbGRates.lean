import EbGClaim
import EbTEnd
import EbPEnd
import FdTraceEnd

/-! Bounds for the glued kernel follow from the spectral two-slab expressions
at strictly positive times. No unshifted coefficient estimate is assumed. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues OsReflection
open WordShift SlabTransfer SlabCoefficients SlabTrace
namespace SlabGluing
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {A : ℕ → SpatialKernel T I}
variable {E : I → T.U.smooth} {B : T.U.BorelCalculus} {G : I → I → ℂ} {J : SpatialKernel T I}

theorem coefficients (d : Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H))
    (g : ShiftedWords B C E) (r : Retreat C) (u : Gram E G)
    (h : Rates B E G A) (a : Joins C A J) : GridCoefficients G C J := by
  intro V
  obtain ⟨m,k,j,D,p,z⟩ := h V
  obtain ⟨_,_,_,o⟩ := grid_control m
  refine ⟨m,k+(j+3),SlabDensity.factor k (j+3)*D,
    mul_nonneg (SlabDensity.factor_pos _ _) p,fun f n => ?_⟩
  have w := (identified B C E G d g r u _ _ n k j).mp (z f n)
  rw [mul_assoc (SlabDensity.factor k (j+3)) D]
  have e : (fun x y => J V f (C (step n) x) (C (step n) y)) = A n V f :=
    funext fun x => funext fun y => a n V f x y
  rw [e]
  exact SlabDensity.coefficient G C _ _ _ _ _ (mul_nonneg p (o f).2.2.1) w

#print axioms SlabGluing.coefficients
end SlabGluing
