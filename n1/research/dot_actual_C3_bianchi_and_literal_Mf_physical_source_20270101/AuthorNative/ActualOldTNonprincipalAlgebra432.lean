import ActualOldTMatrixRealityFactors432
set_option maxHeartbeats 500000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualTMatMapAdd432 {I J:Type}(A B:Matrix I J ℂ):
    (A+B).map star=A.map star+B.map star:=by ext i j; simp
theorem actualTMatMapSub432 {I J:Type}(A B:Matrix I J ℂ):
    (A-B).map star=A.map star-B.map star:=by ext i j; simp
theorem actualTMatMapSmul432 {I J:Type}(z:ℂ)(A:Matrix I J ℂ):
    (z • A).map star=star z • A.map star:=by ext i j; simp [Matrix.smul_apply,smul_eq_mul,star_mul']
theorem actualTMatMapOne432 {I:Type}[DecidableEq I]:
    (1:Matrix I I ℂ).map star=1:=by ext i j; by_cases h:i=j <;> simp [Matrix.one_apply,h]

def actualTNonprincipalForm432
    (a b c d:ℂ)(H:Matrix HistTwo HistTwo ℂ)(D:Matrix HistTwo (Fin 4) ℂ)
    (G F:Matrix (Fin 4) (Fin 4) ℂ)(Ds:Matrix (Fin 4) HistTwo ℂ)
    (F2 Ho:Matrix HistTwo HistTwo ℂ)(Do:Matrix HistTwo (Fin 4) ℂ)
    (Go:Matrix (Fin 4) (Fin 4) ℂ):Matrix HistTwo HistTwo ℂ:=
  a • (H*D*G*F*Ds)+b • (F2*(c • (1:Matrix HistTwo HistTwo ℂ)-d • (Ho*Do*Go*Ds)))

theorem actualTNonprincipalFormStar432
    (a b c d an bn cn dn:ℂ)
    (H Hn:Matrix HistTwo HistTwo ℂ)(D Dn:Matrix HistTwo (Fin 4) ℂ)
    (G F Gn Fn:Matrix (Fin 4) (Fin 4) ℂ)(Ds Dsn:Matrix (Fin 4) HistTwo ℂ)
    (F2 Ho F2n Hon:Matrix HistTwo HistTwo ℂ)(Do Don:Matrix HistTwo (Fin 4) ℂ)
    (Go Gon:Matrix (Fin 4) (Fin 4) ℂ)
    (ha:an=star a)(hb:bn=star b)(hc:cn=star c)(hd:dn=star d)
    (hH:Hn=H.map star)(hD:Dn=D.map star)(hG:Gn=G.map star)(hF:Fn=F.map star)(hDs:Dsn=Ds.map star)
    (hF2:F2n=F2.map star)(hHo:Hon=Ho.map star)(hDo:Don=Do.map star)(hGo:Gon=Go.map star):
    actualTNonprincipalForm432 an bn cn dn Hn Dn Gn Fn Dsn F2n Hon Don Gon=
      (actualTNonprincipalForm432 a b c d H D G F Ds F2 Ho Do Go).map star:=by
  unfold actualTNonprincipalForm432
  simp only [ha,hb,hc,hd,hH,hD,hG,hF,hDs,hF2,hHo,hDo,hGo,
    actualTMatMapAdd432,actualTMatMapSub432,actualTMatMapSmul432,actualTMatMapOne432,actualMatrixConjMul432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTNonprincipalFormStar432
