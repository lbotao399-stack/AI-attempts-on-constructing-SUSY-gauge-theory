import ActualFirstProtectedConnectorSmooth432
import ActualFirstFlatSignedGradientColumn432
import ActualFirstRecordRootedBondFlatResponse432

/-! Exact actual measured flat per-record root gradient. The
remaining hRooted is the literal finite normalized mean derivative
equal to compiled original rootedBond, not an arbitrary derivative
or rank assertion. The B1 smooth proof has already removed
derivative-existence hypotheses for this record. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N:ℕ+){I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}

/-- Actual complete raw gradient hard-half sum, in the literal
reference native MID chart. The sign convention is u(end)-u(start). -/
theorem actualFirstFlatMIDFieldGradient432
    (cutN:Paper.Lattice N)(u:Paper.Lattice (N*2)→Fin 3→ℝ)
    (c:Fin 3)(e:Link N.val):
    actualFirstFlatMIDFieldDerivative432 N cutN (actualFirstPhysicalGradient432 N u) (e,c)=
      gradient (fun x=>u (Paper.fineSite (siteEquiv N cutN x)) c) e:=by
  rcases e with ⟨x,i⟩
  have hx:Paper.fineSite (siteEquiv N cutN (advance x i))=
      Paper.fineSite (siteEquiv N cutN x)+Paper.unitStep i+Paper.unitStep i:=by
    rw [advance_equal,Paper.site_twice]
  simp only [actualFirstFlatMIDFieldDerivative432,actualFirstPhysicalGradient432,
    gradient,firstLink,secondLink,hx] <;> ring

/-- Precise actual flat reference derivative identity: the
same finite Ψ derivative gives the compiled actual rootedBond
on its actual hard input. Author supplies complete H/G and
per-sample product derivative, no new numerical input. -/
def ActualFirstFlatMeasuredRootedReceipt432
    (cutN:Paper.Lattice N)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Prop:=
  ∀ (A:FineCol N→ℝ)(c:Fin 3),
    let Ubar:=sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))
    colorCoeff (fderiv ℝ (actualFirstProtectedJointMean432 N Ubar D) (0,D.zL,D.zR)
      (actualFirstProtectedJointVelocity432 N Ubar D
        (actualFirstFlatMIDFieldDerivative432 N cutN A))*
        star (actualFirstReferencePredictorMatrix432 N cutN
          (Paper.trivialField (N*2)) D)) c=
      actualFirstRecordRootedBondLinear432 D
        (fun e=>actualFirstFlatMIDFieldDerivative432 N cutN A (e,c))

/-- Exactly the same actual measured unit derivative bank gives
the physical root difference on every physical gradient. No
stationary tree choice, sampled tag independence or arbitrary
numerical fit enters this direct actual protected record. -/
theorem actualFirstFlatReferenceDQGradient432
    (cutN:Paper.Lattice N)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hL:0<L)(hzL:D.zL=0)(hzR:D.zR=0)
    (hRooted:ActualFirstFlatMeasuredRootedReceipt432 N cutN D)
    (u:Paper.Lattice (N*2)→Fin 3→ℝ)(c:Fin 3):
    (∑ q:FineCol N,actualFirstReferenceDQValue432 N cutN
      (Paper.trivialField (N*2)) D c q*actualFirstPhysicalGradient432 N u q)=
      u (Paper.fineSite (siteEquiv N cutN D.rootR)) c-
      u (Paper.fineSite (siteEquiv N cutN D.rootL)) c:=by
  simp_rw [mul_comm]
  rw [actualFirstFlatDQFullContractionActual432 N cutN D hL hzL hzR c
    (actualFirstPhysicalGradient432 N u),hRooted]
  have hMid:(fun e=>actualFirstFlatMIDFieldDerivative432 N cutN
      (actualFirstPhysicalGradient432 N u) (e,c))=
      gradient (fun x=>u (Paper.fineSite (siteEquiv N cutN x)) c):=by
    funext e
    exact actualFirstFlatMIDFieldGradient432 N cutN u c e
  rw [hMid,actualFirstRecordRootedBondGradient432 hL]

/-- Physical signed channel measured gradient, using actual
signed stored predecessor, rather than assuming tree-parent
pointwise equivariance. The two physical mapped final roots are
the actual endpoint roots by the earlier true odd-root theorem. -/
theorem actualFirstFlatSignedMeasuredDQGradient432
    (cutN:Paper.Lattice N)(center:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hL:0<L)(hzL:D.zL=0)(hzR:D.zR=0)
    (hRooted:ActualFirstFlatMeasuredRootedReceipt432 N cutN D)
    (u:Paper.Lattice (N*2)→Fin 3→ℝ)(c:Fin 3):
    (∑ q:FineCol N,actualFirstSignedPhysicalColumn432 N h center
      (Paper.trivialField (N*2))
      (actualFirstReferenceDQValue432 N cutN (Paper.trivialField (N*2)) D c)
      q.1 q.2*actualFirstPhysicalGradient432 N u q)=
      u (actualFirstSignedFineSiteAt432 N h center
        (Paper.fineSite (siteEquiv N cutN D.rootR))) c-
      u (actualFirstSignedFineSiteAt432 N h center
        (Paper.fineSite (siteEquiv N cutN D.rootL))) c:=by
  rw [actualFirstFlatSignedColumnGradient432]
  exact actualFirstFlatReferenceDQGradient432 N cutN D hL hzL hzR hRooted
    (fun x=>u (actualFirstSignedFineSiteAt432 N h center x)) c

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatReferenceDQGradient432
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatSignedMeasuredDQGradient432
