import XuGap.ActualOriginalWindowGaugeCanonicalPair
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a b r:Type} [Fintype a] [Fintype b] [Fintype r]
/-- Actual gauge Hessian curvature factorization Kf=dᵀ H d on the
folded cut: positivity and exact kernel follow from the actual
positive curvature metric H and physical curl d. -/
theorem actualWindowGaugeCurvatureQuadratic
    (H:Matrix b b ℝ) (d:Matrix b a ℝ) (u:a→ℝ):
    originalRealQuadratic944 (d.transpose*H*d) u=originalRealQuadratic944 H (d.mulVec u):=by
  simp only [originalRealQuadratic944,star_trivial]
  rw [Matrix.mul_assoc,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,←Matrix.mulVec_mulVec]
/-- Positive curvature metric supplies exact pure-gradient nullspace
when the original discrete curl's actual kernel is the original
root-gradient image. -/
theorem actualWindowGaugeCurvatureKernel
    (H:Matrix b b ℝ) (d:Matrix b a ℝ) (G:Matrix a r ℝ)
    (hH:H.PosDef) (hker:∀ u:a→ℝ,d.mulVec u=0→∃ f:r→ℝ,u=G.mulVec f)
    (hG:d*G=0):
    let Kf:=d.transpose*H*d
    Kf.PosSemidef ∧ Kf*G=0 ∧
      (∀u:a→ℝ,originalRealQuadratic944 Kf u=0→∃ f:r→ℝ,u=G.mulVec f):=by
  let Kf:=d.transpose*H*d
  have hKf:Kf.PosSemidef:=by
    have hp:=hH.posSemidef.conjTranspose_mul_mul_same d
    simpa [Kf,Matrix.conjTranspose_eq_transpose_of_trivial] using hp
  refine ⟨hKf,?_,?_⟩
  · change d.transpose*H*d*G=0
    simp only [Matrix.mul_assoc,hG,Matrix.mul_zero]
  · intro u hu
    have he:=actualWindowGaugeCurvatureQuadratic H d u
    change originalRealQuadratic944 Kf u=_ at he
    have hzero:originalRealQuadratic944 H (d.mulVec u)=0:=he.symm.trans hu
    have hd:d.mulVec u=0:=by
      by_contra hh
      have hp:=hH.2 _ hh
      change 0<originalRealQuadratic944 H (d.mulVec u) at hp
      rw [hzero] at hp
      exact (lt_irrefl 0 hp)
    exact hker u hd
#print axioms actualWindowGaugeCurvatureQuadratic
#print axioms actualWindowGaugeCurvatureKernel
end
end XuGap
