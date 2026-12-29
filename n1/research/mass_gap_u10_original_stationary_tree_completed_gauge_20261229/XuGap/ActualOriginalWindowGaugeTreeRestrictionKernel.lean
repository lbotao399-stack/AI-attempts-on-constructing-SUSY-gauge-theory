import XuGap.ActualOriginalWindowGaugeActualTreeChart
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a b s r:Type} [Fintype a] [Fintype b] [Fintype s] [Fintype r] [DecidableEq r]
/-- Actual root-tree restriction of the original full stationary
Hessian. Exact full gradient nullspace becomes the literal root
gradient nullspace on the physical tree slice J: the original tree
bond condition makes the full potential constant along each rooted
tree. This pays the input kernel for the next actual stationary step. -/
theorem actualWindowGaugeTreeRestrictionKernel
    (H:Matrix b b ℝ) (df:Matrix b s ℝ) (J:Matrix b a ℝ) (G:Matrix a r ℝ)
    (hH:H.PosSemidef) (hHd:H*df=0)
    (hker:∀u:b→ℝ,originalRealQuadratic944 H u=0→∃ φ:s→ℝ,u=df.mulVec φ)
    (hJ:Function.Injective J.mulVec)
    (edge:s→s→Prop) (bond:s→s → b) (rt:s → r) (rootSite:r → s)
    (hpath:∀ x,Relation.ReflTransGen edge x (rootSite (rt x)))
    (hgrad : ∀ (φ : s → ℝ) (x y : s), edge x y → df.mulVec φ (bond x y) = φ y - φ x)
    (hTree : ∀ (u : a → ℝ) (x y : s), edge x y → J.mulVec u (bond x y) = 0)
    (hJG:J*G=df*actualWindowGaugeRootMatrix rt):
    let Kf:=J.transpose*H*J
    Kf.PosSemidef ∧ Kf*G=0 ∧
      (∀u:a→ℝ,originalRealQuadratic944 Kf u=0→∃ f:r→ℝ,u=G.mulVec f):=by
  let Kf:=J.transpose*H*J
  have hPSD:Kf.PosSemidef:=by
    have he:=hH.conjTranspose_mul_mul_same J
    simpa [Kf,Matrix.conjTranspose_eq_transpose_of_trivial] using he
  refine ⟨hPSD,?_,?_⟩
  · change (J.transpose*H*J)*G=0
    simp only [Matrix.mul_assoc,hJG,←Matrix.mul_assoc H df,hHd,Matrix.zero_mul,Matrix.mul_zero]
  · intro u hu
    have e:=actualWindowGaugeCurvatureQuadratic H J u
    change originalRealQuadratic944 Kf u=_ at e
    have hz:originalRealQuadratic944 H (J.mulVec u)=0:=e.symm.trans hu
    obtain ⟨φ,hφ⟩:=hker _ hz
    have hzero:∀ x y,edge x y→φ x=φ y:=by
      intro x y he
      have h:=hTree u x y he
      rw [hφ,hgrad φ x y he] at h
      exact (sub_eq_zero.mp h).symm
    let f:=φ∘rootSite
    have hf:φ=f∘rt:=actualWindowGaugeTreePotential edge rt rootSite hpath φ hzero
    refine ⟨f,hJ ?_⟩
    rw [hφ,Matrix.mulVec_mulVec,hJG,←Matrix.mulVec_mulVec,actualWindowGaugeRootMatrix_read,←hf]
#print axioms actualWindowGaugeTreeRestrictionKernel
end
end XuGap
