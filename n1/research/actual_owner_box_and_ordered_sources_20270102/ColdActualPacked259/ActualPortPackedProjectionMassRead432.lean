import ActualPortCenteredPreMassScale432
import ActualPortMarkedPolynomialSpan432
/-! Fixed same packed projection/reference and arbitrary centered
mass source. The literal native all-rank marked theorem supplies the
undivided read; the exact det-one PRE shear gives centered affine
mass. No independent packed phase or inverse. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortPackedProjectionMassRead432(s:Finset n)(J P:Op n)(r:ℕ)
    (hJ:Jᵀ= -J)(hJr:cc J=J)(hU:J*star J=1)(hB:Commute (cutM sᶜ) J)
    (hP:IsStarProjection P)(hPJ:P*J=J*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf J sᶜ‖=1)(hSupport:∀i j,j∉s→(J*cutM s) i j=0)
    (m a b:ℂ)(ha:a*a*(1-m)=1)(hb:b*b=1-m)(hab:a*b=1)(O:actualPortGrass432 n):
    let B:=cutM sᶜ
    let G:=B-(1-B)
    let C:=J*G
    let D:=B*P+(1-B)*(1-P)
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (actualPortAuxPreKernel432 C ((1-m) • (C*D)+m • C))*actualPortAuxFirstAlg432 O)=
      actualPortMarkedNativeFiber432 s J B []*star (inner ℂ (filled B J)
        (acts (cc (actualPortNativeReaderAlg432 s (J*cutM s) hSupport
          (actualPortGrassGaussian432 (m • C)*
            ExteriorAlgebra.map (b • (1:Op n)).toLin' O))) (filled P J))):=by
  intro B G C D
  let Z:=actualPortGrassGaussian432 (m • C)*ExteriorAlgebra.map (b • (1:Op n)).toLin' O
  have h:=actualPortMarkedPolynomialSpan432 s J P r hJ hJr hU hB hP hPJ hr hcap href hSupport Z
  have hk:actualPortMarkedNativeKernel432 J G D=actualPortAuxPreKernel432 C (C*D):=by
    unfold C actualPortMarkedNativeKernel432 actualPortAuxPreKernel432
    congr 1 <;> noncomm_ring
  have hb0:actualPortAuxFirstAlg432 (n:=n)=ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)):=rfl
  have hm:=actualPortCenteredPreMassAllSources432 C (C*D) m a b ha hb hab O
  rw [←map_mul,hb0] at hm
  rw [hb0]
  rw [←hm]
  change actualPortBerezinLight432 (actualPortGrassGaussian432
    (actualPortAuxPreKernel432 C (C*D))*ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) Z)=_
  rw [←hk]
  exact h
end
end Paper
#print axioms Paper.actualPortPackedProjectionMassRead432
