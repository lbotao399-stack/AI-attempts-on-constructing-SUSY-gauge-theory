import XuGap.ActualOriginalWindowGaugeTransverseDecomposition
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a b s m r:Type} [Fintype a] [Fintype b] [Fintype s] [Fintype m] [Fintype r] [DecidableEq s]
/-- Actual root-lifted transverse chart is injective in the same
physical tree-slice coordinates J. The actual fine site Laplacian
inverse kills the pure gradient after applying dfᵀ; the actual
transverse basis and root read are injective. -/
theorem actualWindowGaugeChartInjective
    (J:Matrix b a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (Vt:Matrix b m ℝ) (df:Matrix b s ℝ) (P:Matrix s m ℝ) (F:Matrix s r ℝ)
    (Li:Matrix s s ℝ) (hLi:Li*(df.transpose*df)=1)
    (hJV:J*V=Vt+df*P) (hJG:J*G=df*F)
    (htr:df.transpose*Vt=0)
    (hVt:Function.Injective Vt.mulVec) (hF:Function.Injective F.mulVec):
    Function.Injective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2):=by
  intro z w hzw
  change V.mulVec z.1+G.mulVec z.2=V.mulVec w.1+G.mulVec w.2 at hzw
  let v:=z.1-w.1
  let f:=z.2-w.2
  have hz:V.mulVec v+G.mulVec f=0:=by
    dsimp [v,f]
    simp only [Matrix.mulVec_sub]
    rw [sub_add_sub_comm,hzw,sub_self]
  have he:=congrArg J.mulVec hz
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hJV,hJG,Matrix.add_mulVec,
    Matrix.mulVec_zero] at he
  have he':Vt.mulVec v+df.mulVec (P.mulVec v+F.mulVec f)=0:=by
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←add_assoc]
    exact he
  have hd:(df.transpose*df).mulVec (P.mulVec v+F.mulVec f)=0:=by
    have he:=congrArg df.transpose.mulVec he'
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,htr,Matrix.zero_mulVec,zero_add,
       Matrix.mulVec_mulVec,Matrix.mulVec_zero] at he
    exact he
  have hL:=congrArg Li.mulVec hd
  have hφ:P.mulVec v+F.mulVec f=0:=by
    rw [Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec,Matrix.mulVec_zero] at hL
    exact hL
  have hv:Vt.mulVec v=0:=by rw [hφ,Matrix.mulVec_zero,add_zero] at he';exact he'
  have hv':v=0:=hVt (by simpa using hv)
  have hf:F.mulVec f=0:=by rw [hv',Matrix.mulVec_zero,zero_add] at hφ;exact hφ
  have hf':f=0:=hF (by simpa using hf)
  exact Prod.ext (sub_eq_zero.mp hv') (sub_eq_zero.mp hf')
#print axioms actualWindowGaugeChartInjective
end
end XuGap
