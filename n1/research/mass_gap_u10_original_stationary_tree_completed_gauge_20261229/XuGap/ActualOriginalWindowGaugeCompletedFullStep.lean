import XuGap.ActualOriginalWindowGaugeCompletedBridge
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
theorem actualWindowGaugeCompletedFullStep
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
    let d1:=d*J
    (Kc.PosSemidef ∧ Kc*dc=0 ∧
      (∀ B:n→ℝ,originalRealQuadratic944 Kc B=0→∃ f:r→ℝ,B=dc.mulVec f)) ∧
    (∀ i j:p,((d1*T)*C⁻¹*(d1*T).transpose+d1*A⁻¹*d1.transpose) i j=
      (d*(H+df*df.transpose)⁻¹*d.transpose) i j):=by
  have h:=actualWindowGaugeFullStep H df J V G Vt Li hH hHd hker hLi hLi' hJ hVtI hVtT hVtS edge bond rt rootSite path hpath hroot hStep hgrad hTree hJV hJG Qr dc Lc hLc hG d hd α hα
  refine ⟨h.1,?_⟩
  intro i j
  have he:=h.2 i j
  have hbridge:=actualWindowGaugeCompletedBridge H df J V Vt (actualWindowGaugePathMatrix path*Vt) d hH hHd hd hJV
  have hcurl:=actualWindowGaugeCompletedCurl H df Vt Li hLi' hH hHd hker hVtI hVtT hVtS d hd
  exact he.trans (congrFun (congrFun (hbridge.trans hcurl.symm) i) j)
#print axioms actualWindowGaugeCompletedFullStep
end
end XuGap
