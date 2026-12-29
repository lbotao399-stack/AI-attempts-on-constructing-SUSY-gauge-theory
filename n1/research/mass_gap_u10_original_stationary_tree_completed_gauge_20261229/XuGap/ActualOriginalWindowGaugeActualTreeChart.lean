import XuGap.ActualOriginalWindowGaugeTreeMatrices
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a b s m r n:Type} [Fintype a] [Fintype b] [Fintype s] [Fintype m] [Fintype r] [Fintype n]
 [DecidableEq s] [DecidableEq b] [DecidableEq r]
/-- Actual original tree-slice transverse/root chart is bijective
under its literal full-link embedding J and original root paths.
Its root lift and path incidence are constructed, not separate
input matrices. The finite index relabeling used for the exact
normalized Gaussian ratio follows from this same chart. -/
theorem actualWindowGaugeActualTreeChart
    (J:Matrix b a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (Vt:Matrix b m ℝ) (df:Matrix b s ℝ)
    (Li:Matrix s s ℝ)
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
    (hJG:J*G=df*actualWindowGaugeRootMatrix rt):
    Function.Bijective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2) ∧
      Nonempty ((a⊕n)≃m⊕(n⊕r)):=by
  let P:=actualWindowGaugePathMatrix path*Vt
  let F:=actualWindowGaugeRootMatrix rt
  have hF:Function.Injective F.mulVec:=actualWindowGaugeRootMatrix_injective rt rootSite (fun k=>(hroot k).1)
  have hI:=actualWindowGaugeChartInjective J V G Vt df P F Li hLi' hJV hJG hVtT hVtI hF
  have hPRead:=actualWindowGaugePathLift_read path rt Vt
  have hFRead:=actualWindowGaugeRootMatrix_read rt
  have hS:=actualWindowGaugeTreeChartOnto J V G Vt df P F Li hLi hJV hJG hJ hVtS edge bond rt rootSite path hpath hroot hStep hgrad hTree hPRead hFRead
  have hB:Function.Bijective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2):=⟨hI,hS⟩
  exact ⟨hB,actualWindowGaugeChartDimension V G hB⟩
#print axioms actualWindowGaugeActualTreeChart
end
end XuGap
