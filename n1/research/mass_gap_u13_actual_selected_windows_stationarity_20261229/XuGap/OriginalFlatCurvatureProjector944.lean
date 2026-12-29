import XuGap.OriginalFlatTransversePrecision944

/-! Actual meromorphic curvature range projection Π⁰ in (8.20).
Its complementary term is annihilated on both stated sides, with
the same actual coarse covariance and transverse precision. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {C S V:Type*} [Fintype C] [Fintype S] [Fintype V]
 [DecidableEq C] [DecidableEq V]

def originalFlatCurvatureProjector944 (H:Matrix V V ℂ) (d:Matrix V C ℂ)
    (G:Matrix C C ℂ):Matrix V V ℂ:=H*d*G*dᴴ

theorem originalFlatCurvatureProjectorSides944 (H:Matrix V V ℂ) (d:Matrix V C ℂ)
    (G Gi K:Matrix C C ℂ) (q:Matrix C S ℂ) (r:Matrix S S ℂ)
    (hK:dᴴ*H*d=K) (hKG:K*G=1-Gi*q*r*qᴴ)
    (hGK:G*K=1-q*r*qᴴ*Gi) (hq:d*q=0):
    dᴴ*(1-originalFlatCurvatureProjector944 H d G)=0 ∧
      (1-originalFlatCurvatureProjector944 H d G)*(H*d)=0:=by
  have hq':qᴴ*dᴴ=0:=by rw [←Matrix.conjTranspose_mul,hq,Matrix.conjTranspose_zero]
  constructor
  · unfold originalFlatCurvatureProjector944
    rw [Matrix.mul_sub,Matrix.mul_one]
    simp only [←Matrix.mul_assoc]
    rw [hK,hKG,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (Gi*q*r) qᴴ dᴴ,
      hq',Matrix.mul_zero,sub_zero,sub_self]
  · unfold originalFlatCurvatureProjector944
    rw [Matrix.sub_mul,Matrix.one_mul]
    have hp:H*d*G*dᴴ*(H*d)=H*d:=by
      calc
        _=H*d*(G*(dᴴ*H*d)):=by simp only [Matrix.mul_assoc]
        _=H*d:=by
          rw [hK,hGK,Matrix.mul_sub,Matrix.mul_one]
          have hz:H*d*(q*r*qᴴ*Gi)=0:=by
            simp only [←Matrix.mul_assoc]
            rw [Matrix.mul_assoc H d q,hq,Matrix.mul_zero,Matrix.zero_mul,
              Matrix.zero_mul,Matrix.zero_mul]
          rw [hz,sub_zero]
    rw [hp,sub_self]

#print axioms originalFlatCurvatureProjectorSides944
end XuGap
