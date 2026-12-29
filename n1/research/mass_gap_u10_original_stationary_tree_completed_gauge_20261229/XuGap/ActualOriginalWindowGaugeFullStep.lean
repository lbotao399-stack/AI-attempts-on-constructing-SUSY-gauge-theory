import XuGap.ActualOriginalWindowGaugeTreeRestrictionKernel
import XuGap.ActualOriginalWindowGaugeStationaryKernel
namespace XuGap
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Matrix
variable {a b s m r n p:Type} [Fintype a] [Fintype b] [Fintype s] [Fintype m] [Fintype r] [Fintype n]
 [DecidableEq a] [DecidableEq b] [DecidableEq s] [DecidableEq m] [DecidableEq r] [DecidableEq n]
/-- Literal actual original flat Window stationary gauge step and
same physical transverse curl pair. Full prior H has the actual
gradient-only kernel. Original tree paths and transverse basis
construct the same root chart bijection; the stationary update
preserves full coarse gradient-only kernel and gives the exact
physical normalized covariance identity. All individual inverses,
positive cut blocks, dimension relabeling and chart bijection are
derived, not fitted. No uniform rate/no nonlinear assertion. -/
theorem actualWindowGaugeFullStep
    (H:Matrix b b ℝ) (df:Matrix b s ℝ)
    (J:Matrix b a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (Vt:Matrix b m ℝ) (Li:Matrix s s ℝ)
    (hH:H.PosSemidef) (hHd:H*df=0)
    (hker:∀u:b→ℝ,originalRealQuadratic944 H u=0→∃ φ:s→ℝ,u=df.mulVec φ)
    (hLi:(df.transpose*df)*Li=1) (hLi':Li*(df.transpose*df)=1)
    (hJ:Function.Injective J.mulVec)
    (hVtI:Function.Injective Vt.mulVec) (hVtT:df.transpose*Vt=0)
    (hVtS:∀v:b→ℝ,df.transpose.mulVec v=0→∃ c:m→ℝ,Vt.mulVec c=v)
    (edge:s→s→Prop) (bond:s→s → b) (rt:s → r) (rootSite:r → s)
    (path:s → List b)
    (hpath:∀ x,Relation.ReflTransGen edge x (rootSite (rt x)))
    (hroot:∀ k,rt (rootSite k)=k ∧ path (rootSite k)=[])
    (hStep : ∀ (x y : s), edge x y → rt x = rt y ∧ path x = (bond x y) :: path y)
    (hgrad : ∀ (φ : s → ℝ) (x y : s), edge x y → df.mulVec φ (bond x y) = φ y - φ x)
    (hTree : ∀ (u : a → ℝ) (x y : s), edge x y → J.mulVec u (bond x y) = 0)
    (hJV:J*V=Vt+df*(actualWindowGaugePathMatrix path*Vt))
    (hJG:J*G=df*actualWindowGaugeRootMatrix rt)
    (Qr:Matrix n a ℝ) (dc:Matrix n r ℝ) (Lc:Matrix r r ℝ)
    (hLc:Lc*(dc.transpose*dc)=1) (hG:Qr*G=dc)
    (d:Matrix p b ℝ) (hd:d*df=0) (α:ℝ) (hα:0<α):
    let Kf:=J.transpose*H*J
    let A:=Kf+α • (Qr.transpose*Qr)
    let X:=α • Qr.transpose
    let T:=A⁻¹*X
    let Kc:=α • (1:Matrix n n ℝ)-X.transpose*A⁻¹*X
    let C:=α • (1:Matrix n n ℝ)+dc*dc.transpose-X.transpose*A⁻¹*X
    let K:=V.transpose*Kf*V
    let d1:=d*J
    (Kc.PosSemidef ∧ Kc*dc=0 ∧
      (∀ B:n→ℝ,originalRealQuadratic944 Kc B=0→∃ f:r→ℝ,B=dc.mulVec f)) ∧
    (∀ i j:p,((d1*T)*C⁻¹*(d1*T).transpose+d1*A⁻¹*d1.transpose) i j=
      ((d1*V)*K⁻¹*(d1*V).transpose) i j):=by
  dsimp only
  obtain ⟨hKf,hKg,hKker⟩:=actualWindowGaugeTreeRestrictionKernel H df J G hH hHd hker hJ edge bond rt rootSite hpath hgrad hTree hJG
  obtain ⟨hVG,⟨e⟩⟩:=actualWindowGaugeActualTreeChart (n:=n) J V G Vt df Li hLi hLi' hJ hVtI hVtT hVtS edge bond rt rootSite path hpath hroot hStep hgrad hTree hJV hJG
  have hd1:(d*J)*G=0:=by rw [Matrix.mul_assoc,hJG,←Matrix.mul_assoc,hd,Matrix.zero_mul]
  refine ⟨actualWindowGaugeStationaryKernel _ Qr G dc Lc hLc hKf hKg hKker hG α hα,?_⟩
  intro i j
  exact actualWindowGaugeCanonicalPair e _ Qr V G dc Lc hLc hKf hKg hKker hVG.1 hG (d*J) hd1 α hα i j
#print axioms actualWindowGaugeFullStep
end
end XuGap
