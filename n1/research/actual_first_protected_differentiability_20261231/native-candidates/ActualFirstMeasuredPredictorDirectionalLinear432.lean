import ActualFirstProtectedReferenceDQ432
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Literal actual fixed protected frame and predictor directional
germ reentry. Differentiability is required on the explicitly
constructed actual Y and normalized connector functions, not a
numerical linear row or fitted interpolation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N:ℕ+)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstReferenceFrameVelocityLinear432
    (Ubar:Config N.val)(W:ActualFramePairRoutes N.val I FrameOrder)
    (z:FrameVec I)(b:ActualFrameInput N.val)
    (hY:DifferentiableAt ℝ (fun a=>actualFrameY Ubar W a z) 0):
    actualFirstReferenceFrameVelocity432 N Ubar W z b=
      -(actualFrameJacobian Ubar W 0 z)⁻¹ *ᵥ
        (fderiv ℝ (fun a=>actualFrameY Ubar W a z) 0 b):=by
  have ht:HasDerivAt (fun t:ℝ=>t • b) b 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const b
  have hd:=hY.hasFDerivAt.comp_hasDerivAt_of_eq ht (by simp)
  unfold actualFirstReferenceFrameVelocity432
  rw [fderiv_apply_one_eq_deriv,hd.deriv]
  simp [Matrix.neg_mulVec]

theorem actualFirstReferenceFrameVelocitySum432 {Q:Type}[Fintype Q]
    (Ubar:Config N.val)(W:ActualFramePairRoutes N.val I FrameOrder)
    (z:FrameVec I)(b:Q→ActualFrameInput N.val)(a:Q→ℝ)
    (hY:DifferentiableAt ℝ (fun q=>actualFrameY Ubar W q z) 0):
    actualFirstReferenceFrameVelocity432 N Ubar W z (∑ q,a q • b q)=
      ∑ q,a q • actualFirstReferenceFrameVelocity432 N Ubar W z (b q):=by
  simp_rw [actualFirstReferenceFrameVelocityLinear432 N Ubar W z _ hY,
    map_sum,map_smul,Matrix.mulVec_sum,Matrix.mulVec_smul]

variable {L J:ℕ}

def actualFirstProtectedJointMean432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (v:ActualFrameInput N.val×FrameVec I×FrameVec I):Mat2:=
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR
      D.lift D.σL D.σR v.1 v.2.1 v.2.2 D.r0 L J D.axis D.member)

def actualFirstProtectedJointVelocity432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (b:ActualFrameInput N.val):ActualFrameInput N.val×FrameVec I×FrameVec I:=
  (b,actualFirstReferenceFrameVelocity432 N Ubar
    (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b,
    actualFirstReferenceFrameVelocity432 N Ubar
      (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b)

theorem actualFirstProtectedJointVelocitySum432 {Q:Type}[Fintype Q]
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (b:Q→ActualFrameInput N.val)(a:Q→ℝ)
    (hL:DifferentiableAt ℝ (fun q=>actualFrameY Ubar
      (actualOrderedFrameTable D.rootL D.lift D.σL) q D.zL) 0)
    (hR:DifferentiableAt ℝ (fun q=>actualFrameY Ubar
      (actualOrderedFrameTable D.rootR D.lift D.σR) q D.zR) 0):
    actualFirstProtectedJointVelocity432 N Ubar D (∑ q,a q • b q)=
      ∑ q,a q • actualFirstProtectedJointVelocity432 N Ubar D (b q):=by
  ext
  all_goals simp [actualFirstProtectedJointVelocity432,actualFirstReferenceFrameVelocitySum432,
    hL,hR]

/-- Actual measured one unit coefficient, with the derivative of
the explicitly actual joint normalized mean. Same fixed physical
copy and record, no new q-specific choice. -/
theorem actualFirstReferenceDQJointDerivative432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(q:FineCol N)
    (hMean:DifferentiableAt ℝ
      (actualFirstProtectedJointMean432 N (sourceConfig N cutN (Paper.fermionLinks Ucopy)) D)
      (0,D.zL,D.zR)):
    let Ubar:=sourceConfig N cutN (Paper.fermionLinks Ucopy)
    let b:=actualFirstMIDInputDerivative432 N cutN Ucopy q
    actualFirstReferenceDQValue432 N cutN Ucopy D a q=
      colorCoeff (fderiv ℝ (actualFirstProtectedJointMean432 N Ubar D) (0,D.zL,D.zR)
        (actualFirstProtectedJointVelocity432 N Ubar D b)*
          star (actualFirstReferencePredictorMatrix432 N cutN Ucopy D)) a:=by
  dsimp
  let Ubar:=sourceConfig N cutN (Paper.fermionLinks Ucopy)
  let b:=actualFirstMIDInputDerivative432 N cutN Ucopy q
  let v:=actualFirstProtectedJointVelocity432 N Ubar D b
  have ht:HasDerivAt (fun t:ℝ=>(0,D.zL,D.zR)+t • v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (0,D.zL,D.zR)
  have hd:=hMean.hasFDerivAt.comp_hasDerivAt_of_eq ht (by simp)
  unfold actualFirstReferenceDQValue432
  congr 2
  simpa [actualFirstReferencePredictorGerm432,actualFirstProtectedJointMean432,
    actualFirstProtectedJointVelocity432,v,b,Ubar,Function.comp_def] using hd.deriv

/-- Actual hard-flat MID derivative is the sum of BOTH literal
physical stored halves, in native link/color coordinates. -/
def actualFirstFlatMIDFieldDerivative432
    (cutN:Paper.Lattice N)(A:FineCol N→ℝ):ActualFrameInput N.val:=
  fun e=>
    let b:CoarseLink N:=(siteEquiv N cutN e.1.1,e.1.2)
    A (firstLink N b,e.2)+A (secondLink N b,e.2)

theorem actualFirstFlatMIDUnitDerivative432
    (cutN:Paper.Lattice N)(q:FineCol N)(e:Link N.val×Fin 3):
    actualFirstMIDInputDerivative432 N cutN (Paper.trivialField (N*2)) q e=
      actualFirstFlatMIDFieldDerivative432 N cutN (fun r=>if r=q then 1 else 0) e:=by
  have hone:sourceLink (1:Paper.SU2)=1:=rfl
  unfold actualFirstMIDInputDerivative432 actualHardMidTangent
    actualFirstFlatMIDFieldDerivative432
  simp only [Paper.trivialField,hone,inv_one,fund_one,one_mul,mul_one,colorCoeff_add]
  split <;> split <;> simp_all [colorCoeff_basis,eq_comm]
  all_goals fin_cases e.2 <;> simp [colorCoeff]

theorem actualFirstFlatMIDFieldDerivativeSum432
    (cutN:Paper.Lattice N)(A:FineCol N→ℝ):
    (∑q:FineCol N,A q • actualFirstMIDInputDerivative432 N cutN
      (Paper.trivialField (N*2)) q)=actualFirstFlatMIDFieldDerivative432 N cutN A:=by
  classical
  funext e
  simp [actualFirstFlatMIDUnitDerivative432,actualFirstFlatMIDFieldDerivative432,
    Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,mul_ite]

/-- Contract the entire measured physical dQ column table before
any absolute majorant, with one actual reference protected
record. The result is the true full directional derivative on
the literal actual hard midpoint b(A), not an arbitrary sum of
separately fitted unit columns. -/
theorem actualFirstFlatDQFullContraction432
    (cutN:Paper.Lattice N)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(A:FineCol N→ℝ)
    (hL:DifferentiableAt ℝ (fun q=>actualFrameY
      (sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2))))
      (actualOrderedFrameTable D.rootL D.lift D.σL) q D.zL) 0)
    (hR:DifferentiableAt ℝ (fun q=>actualFrameY
      (sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2))))
      (actualOrderedFrameTable D.rootR D.lift D.σR) q D.zR) 0)
    (hMean:DifferentiableAt ℝ
      (actualFirstProtectedJointMean432 N
        (sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))) D)
      (0,D.zL,D.zR)):
    let Ubar:=sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))
    (∑ q:FineCol N,A q*actualFirstReferenceDQValue432 N cutN
      (Paper.trivialField (N*2)) D a q)=
      colorCoeff (fderiv ℝ (actualFirstProtectedJointMean432 N Ubar D)
        (0,D.zL,D.zR)
        (actualFirstProtectedJointVelocity432 N Ubar D
          (actualFirstFlatMIDFieldDerivative432 N cutN A))*
          star (actualFirstReferencePredictorMatrix432 N cutN (Paper.trivialField (N*2)) D)) a:=by
  classical
  dsimp
  simp_rw [actualFirstReferenceDQJointDerivative432 N cutN
    (Paper.trivialField (N*2)) D a _ hMean]
  rw [←actualFirstFlatMIDFieldDerivativeSum432 N cutN A,
    actualFirstProtectedJointVelocitySum432 N _ D _ A hL hR]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,
    colorCoeff_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [show A q • (fderiv ℝ (actualFirstProtectedJointMean432 N _ D)
    (0,D.zL,D.zR) (actualFirstProtectedJointVelocity432 N _ D
      (actualFirstMIDInputDerivative432 N cutN (Paper.trivialField (N*2)) q)) *
        star (actualFirstReferencePredictorMatrix432 N cutN (Paper.trivialField (N*2)) D))=
      ((A q:ℂ) • (fderiv ℝ (actualFirstProtectedJointMean432 N _ D)
    (0,D.zL,D.zR) (actualFirstProtectedJointVelocity432 N _ D
      (actualFirstMIDInputDerivative432 N cutN (Paper.trivialField (N*2)) q)) *
        star (actualFirstReferencePredictorMatrix432 N cutN (Paper.trivialField (N*2)) D))) from rfl,
    colorCoeff_smul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstReferenceFrameVelocityLinear432
#print axioms Step17Source.Occupied.HardTwo.actualFirstReferenceDQJointDerivative432
