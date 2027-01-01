import ActualPortMarkedPolynomialSpan432
/-! Actual old all-rank PRE read as a fixed anti-linear functional
of the ket. Real heat subset scalar coefficients pass unchanged,
with the same literal reference and no per-configuration division. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
def actualPortHeatPackedReader432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)
    (O:actualPortGrass432 n)(w:Wave n):ℂ:=
  actualPortMarkedNativeFiber432 s J (cutM sᶜ) []*
    star (inner ℂ (filled (cutM sᶜ) J)
      (acts (cc (actualPortNativeReaderAlg432 s (J*cutM s) hSupport O)) w))

theorem actualPortHeatPackedReaderList432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)(O:actualPortGrass432 n)
    (l:List (ℂ×Wave n))(hr:∀e∈l,star e.1=e.1):
    actualPortHeatPackedReader432 s J hSupport O ((l.map fun e=>e.1 • e.2).sum)=
      (l.map fun e=>e.1*actualPortHeatPackedReader432 s J hSupport O e.2).sum:=by
  induction l with
  | nil=>simp [actualPortHeatPackedReader432]
  | cons e l ih=>
    simp only [List.map_cons,List.sum_cons]
    unfold actualPortHeatPackedReader432 at ih ⊢
    simp only [map_add,map_smul,inner_add_right,inner_smul_right,star_add,star_mul,mul_add]
    rw [hr e (by simp),ih (fun x hx=>hr x (by simp [hx]))]
    ring

theorem actualPortHeatPackedReaderProjection432(s:Finset n)(J P:Op n)(r:ℕ)
    (hJ:Jᵀ= -J)(hJr:cc J=J)(hU:J*star J=1)(hB:Commute (cutM sᶜ) J)
    (hP:IsStarProjection P)(hPJ:P*J=J*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf J sᶜ‖=1)(hSupport:∀i j,j∉s→(J*cutM s) i j=0)
    (O:actualPortGrass432 n):
    actualPortHeatPackedReader432 s J hSupport O (filled P J)=
      actualPortMarkedNativeFiberPoly432 s J P
        (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) O):=
  (actualPortMarkedPolynomialSpan432 s J P r hJ hJr hU hB hP hPJ hr hcap href hSupport O).symm
end
end Paper
#print axioms Paper.actualPortHeatPackedReaderList432
#print axioms Paper.actualPortHeatPackedReaderProjection432
