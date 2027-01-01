import ActualOldNativeFivePhysicalCovariantJet432
/-! Literal Five scalar Hessian two independent radial directions
at the assigned root. Both actual factors have zero constant;
therefore the bidegree(1,1) product receives exactly the two
crossed first-coefficient terms. This proves the algebraic read
of the mixed physical-source coefficient, not a joint analytic
Taylor theorem for the full interacting insertion. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {n:ℕ}[NeZero n]
def fivePhysicalTransportedDerivativeCoeff432(A:RawTopPhysicalPotential432 n)(x:Site n)
    (k i j:Fin 4)(a:Fin 3):ℝ:=
  (fivePhysicalTransportedCloverCoeff432 A x [.inl k] i j a-
    fivePhysicalTransportedCloverCoeff432 A x [.inr k] i j a)/2

theorem fivePhysicalGaugeMixedRead432(x:Site n)(hn:8<n)
    (B:Fin 3→FiveConstantCurv432)(T:Fin 3→FiveAffineCurv432)
    (hB:∀a i j,B a i j= -B a j i)(hT:∀a s i j,T a s i j= -T a s j i)
    (hclosed:∀a i j k,T a i j k+T a j k i+T a k i j=0)
    (μ ν k i j:Fin 4):
    let A0:=fivePhysicalColorAffine432 x 4 B 0
    let A1:=fivePhysicalColorAffine432 x 4 0 T
    let y:=fiveLiftSite432 x 0
    (∑a:Fin 3,(
       fivePhysicalCoeffClover432 A0 y μ ν a*
        fivePhysicalTransportedDerivativeCoeff432 A1 y k i j a+
       fivePhysicalCoeffClover432 A1 y μ ν a*
        fivePhysicalTransportedDerivativeCoeff432 A0 y k i j a))=
      ∑a:Fin 3,B a μ ν*T a k i j:=by
  let A0:=fivePhysicalColorAffine432 x 4 B 0
  let A1:=fivePhysicalColorAffine432 x 4 0 T
  let y:=fiveLiftSite432 x 0
  change (∑a:Fin 3,(fivePhysicalCoeffClover432 A0 y μ ν a*
    fivePhysicalTransportedDerivativeCoeff432 A1 y k i j a+
    fivePhysicalCoeffClover432 A1 y μ ν a*
    fivePhysicalTransportedDerivativeCoeff432 A0 y k i j a))=_
  have hz:fiveLiftBound432 0 (0:LiftVector):=fun a=>by simp
  have hz1:fiveLiftBound432 1 (0:LiftVector):=fun a=>by simp
  have hB0:∀(a:Fin 3)(i j:Fin 4),(0:Fin 3→FiveConstantCurv432) a i j=-(0:Fin 3→FiveConstantCurv432) a j i:=by simp
  have hT0:∀(a:Fin 3)(s i j:Fin 4),(0:Fin 3→FiveAffineCurv432) a s i j=-(0:Fin 3→FiveAffineCurv432) a s j i:=by simp
  have hC0:∀(a:Fin 3)(i j k:Fin 4),(0:Fin 3→FiveAffineCurv432) a i j k+(0:Fin 3→FiveAffineCurv432) a j k i+(0:Fin 3→FiveAffineCurv432) a k i j=0:=by simp
  apply Finset.sum_congr rfl
  intro a _
  have hc0:=fivePhysicalCoeffCloverEq432 x 1 (by omega) B 0 hB hT0 hC0 0 hz1 μ ν a
  have hc1:=fivePhysicalCoeffCloverEq432 x 1 (by omega) 0 T hB0 hT hclosed 0 hz1 μ ν a
  have hd0:=fivePhysicalTransportedCenteredJet432 x 0 (by omega) B 0 hB hT0 hC0 0 hz i j k a
  have hd1:=fivePhysicalTransportedCenteredJet432 x 0 (by omega) 0 T hB0 hT hclosed 0 hz i j k a
  change fivePhysicalCoeffClover432 A0 y μ ν a*fivePhysicalTransportedDerivativeCoeff432 A1 y k i j a+
    fivePhysicalCoeffClover432 A1 y μ ν a*fivePhysicalTransportedDerivativeCoeff432 A0 y k i j a=_
  unfold fivePhysicalTransportedDerivativeCoeff432
  change fivePhysicalCoeffClover432 A0 y μ ν a= _ at hc0
  change fivePhysicalCoeffClover432 A1 y μ ν a= _ at hc1
  rw [hc0,hc1]
  simp only [fiveLiftReal432,Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rw [show (fivePhysicalTransportedCloverCoeff432 A1 y [.inl k] i j a-
      fivePhysicalTransportedCloverCoeff432 A1 y [.inr k] i j a)/2=T a k i j from hd1]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fivePhysicalGaugeMixedRead432
