import Mathlib.Analysis.CStarAlgebra.GelfandDuality
noncomputable section
namespace XuGap
variable {X Z A:Type} [TopologicalSpace X] [Semiring Z] [Star Z] [Algebra ℂ Z]
 [Semiring A] [Star A] [Algebra ℂ A]
 (e:Z ≃⋆ₐ[ℂ] C(X,ℂ)) (j:Z→⋆ₐ[ℂ]A)
def actualCenterGelfandReadGeneric:C(X,ℂ)→⋆ₐ[ℂ]A:=
  j.comp (e.symm:C(X,ℂ)→⋆ₐ[ℂ]Z)
theorem actualCenterGelfandReadGeneric_apply (f:C(X,ℂ)):
    actualCenterGelfandReadGeneric e j f=j (e.symm f):=rfl
#print axioms XuGap.actualCenterGelfandReadGeneric_apply
end XuGap
