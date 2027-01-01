import ActualOldNativeCurvatureAdjointCore432
/-! Exact real three-color contour contraction with actual local
adjoint orthogonality, suitable for original ell·DF sums. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {F:Type}[Fintype F]
local notation "R"=>actualOldNativeAdjointReal432
local notation "Mat"=>Matrix (Fin 3) (Fin 3) ℝ

theorem actualOldNativeFineContourGaugeContraction432(g0:SU2)(g:F→SU2)(L L':F→Mat)
    (D D':F→Fin 3→ℝ)
    (hL:∀f,L' f=R g0*L f*(R (g f))ᵀ)
    (hD:∀f,D' f=R (g f)*ᵥD f):
    (∑f:F,L' f*ᵥD' f)=R g0*ᵥ(∑f:F,L f*ᵥD f):=by
  have he:∀f,L' f*ᵥD' f=R g0*ᵥ(L f*ᵥD f):=by
    intro f
    rw [hL,hD,Matrix.mulVec_mulVec,Matrix.mul_assoc (R g0*L f),actualOldNativeAdjointRealLeft432,mul_one,
      Matrix.mulVec_mulVec]
  simp_rw [he]
  exact (map_sum (R g0).mulVecLin _ _).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineContourGaugeContraction432
