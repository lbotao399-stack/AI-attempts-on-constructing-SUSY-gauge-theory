import XuGap.SharpLowSharp
import XuGap.SharpLowBest

/-!
# Minimal high residual on any visible low space

The comparison uses the original, unnormalized measurement. The
reference projection remains the closed spectral projection.
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] [Fintype ι]
    {b : OrthonormalBasis ι ℂ E} {e : ι → ℝ} {B : E →ₗ[ℂ] Y} {q c : ℝ}
    (hc : 0 < c) (hc' : c < 1) (h : Angle b e q c (retainedSpace B))
    {x y : E} (hy : B y = B x)

include hy in
theorem same_initial : retainedSpace B y = retainedSpace B x := by
  rw [← sub_eq_zero,← map_sub,retained_null,map_sub,hy,sub_self]

include h hy

theorem Angle.best :
    let L := project b e q
    let z := recover hc hc' (retainedSpace B) L x
    ‖hidden L y‖^2 = ‖hidden L z‖^2 + ‖hidden L (y-z)‖^2 :=
  best_identity hc hc' (retained_orthogonal B) (project_orthogonal b e q)
    h.projected x y (same_initial hy)

theorem Angle.unique
    (he : ‖hidden (project b e q) y‖^2 ≤
      ‖hidden (project b e q) (recover hc hc' (retainedSpace B) (project b e q) x)‖^2) :
    y = recover hc hc' (retainedSpace B) (project b e q) x :=
  best_unique hc hc' (retained_orthogonal B) (project_orthogonal b e q)
    h.projected x y (same_initial hy) he

#print axioms XuGap.SharpLow.same_initial
#print axioms XuGap.SharpLow.Angle.best
#print axioms XuGap.SharpLow.Angle.unique

end XuGap.SharpLow
