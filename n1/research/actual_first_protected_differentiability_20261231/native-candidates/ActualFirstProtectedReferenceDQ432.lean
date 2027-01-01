import ActualFirstProtectedPredictorReadAgreement432
import ActualCompoundSelectedCurvatureJet432
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Actual nonflat protected first reference dQ, computed from
literal hard-half left tangent, true complete finite frame H/Y
and true rooted frame connector mean. No arbitrary dQ array.
Actual protected branch IFT and same-tag root data are explicit
physical source contracts, not new independently fitted Q. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N:ℕ+)

/-- Actual first hard fine left-strike in one physical color
coordinate, followed by literal two-link right-trivialized
MID tangent and native iPauli read. Both actual physical halves
retained; no independent MID strike. -/
def actualFirstMIDInputDerivative432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))(q:FineCol N):
    ActualFrameInput N.val:=
  fun e=>colorCoeff
    (actualHardMidTangent N Ucopy
      (fun l=>if l=q.1 then colorBasis q.2 else 0)
      (siteEquiv N cutN e.1.1,e.1.2)) e.2

/-- True derivative of copied physical MID logarithm on one
reference direction is zero when neither actual hard half
is the varied physical fine link. The physical source of the
coordinate comparison is actualHardMidRightTangent. -/
theorem actualFirstMIDInputDerivativeOutside432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (q:FineCol N)(e:Link N.val)(c:Fin 3)
    (h1:q.1≠firstLink N (siteEquiv N cutN e.1,e.2))
    (h2:q.1≠secondLink N (siteEquiv N cutN e.1,e.2)):
    actualFirstMIDInputDerivative432 N cutN Ucopy q (e,c)=0:=by
  unfold actualFirstMIDInputDerivative432 actualHardMidTangent
  simp [Ne.symm h1,Ne.symm h2] <;> fin_cases c <;> simp [colorCoeff]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Exact directional implicit frame velocity on the actual
protected nonflat copied branch, using its literal completed
Y and H. The directional t-line derivative equals B b by
linearity of Frechet derivative; no independent B supplied.
The original protected analytic root is the source of this
unique derivative in the true positive H gap. -/
def actualFirstReferenceFrameVelocity432
    (Ubar:Config N.val)(W:ActualFramePairRoutes N.val I FrameOrder)
    (z:FrameVec I)(b:ActualFrameInput N.val):FrameVec I:=
  let H:=actualFrameJacobian Ubar W 0 z
  -(H⁻¹ *ᵥ (fderiv ℝ (fun t:ℝ=>actualFrameY Ubar W (t • b) z) 0 1))

theorem actualFirstReferenceFrameVelocityOutside432
    (Ubar:Config N.val)(W:ActualFramePairRoutes N.val I FrameOrder)
    (z:FrameVec I)(b:ActualFrameInput N.val)
    (hb:∀e∈actualFrameFullReadLinks W,∀c,b (e,c)=0):
    actualFirstReferenceFrameVelocity432 N Ubar W z b=0:=by
  have hh:(fun t:ℝ=>actualFrameY Ubar W (t • b) z)=
      fun _=>actualFrameY Ubar W 0 z:=by
    funext t
    apply actualFrameYInputReads W Ubar _ _ z
    intro e he c
    simp [hb e he c]
  unfold actualFirstReferenceFrameVelocity432
  rw [hh]
  simp

/-- True one physical reference coarse bond's actual protected
patch record. rootL/rootR true spacing and each member exact
lift are held, and zL/zR are the actual normalized minimizing
roots in the copied nonflat MID field. -/
structure ActualFirstProtectedBondRecord432 (L J:ℕ) where
  rootL : Site N.val
  rootR : Site N.val
  axis : Fin 4
  lift : I→LiftVector
  σL : FrameOrder
  σR : FrameOrder
  r0 : I
  member : ActualFirstVariableOffsetChoice L J→I
  zL : FrameVec I
  zR : FrameVec I
  rootLift : lift r0=0
  memberLift : ∀d,lift (member d)=actualFirstVariableOffset L J d
  rootSpacing : endSigned rootL (List.replicate L (.inl axis))=rootR

variable {L J:ℕ}

/-- Actual first protected reference normalized predictor, at
the copied input itself. Matrix group normalization source is
the literal original quaternion projected average. -/
def actualFirstReferencePredictorMatrix432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Mat2:=
  let Ubar:=sourceConfig N cutN (Paper.fermionLinks Ucopy)
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      0 D.zL D.zR D.r0 L J D.axis D.member)

/-- Actual first reference protected Q derivative germ. Replace
only the true MID relative log and actual frame stationary branch
by their first Taylor germ; the physical first derivative of
the full normalized predictor is unchanged by this replacement. -/
def actualFirstReferencePredictorGerm432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (q:FineCol N)(t:ℝ):Mat2:=
  let Ubar:=sourceConfig N cutN (Paper.fermionLinks Ucopy)
  let b:=actualFirstMIDInputDerivative432 N cutN Ucopy q
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let vL:=actualFirstReferenceFrameVelocity432 N Ubar WL D.zL b
  let vR:=actualFirstReferenceFrameVelocity432 N Ubar WR D.zR b
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      (t • b) (D.zL+t • vL) (D.zR+t • vR) D.r0 L J D.axis D.member)

/-- Literal actual (10.15) predictor derivative coefficient:
the library's dQ reads the moving Q tangent on the right by Q⁻¹
(actual star on normalized SU2), in native iPauli coordinates. -/
def actualFirstReferenceDQValue432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(q:FineCol N):ℝ:=
  colorCoeff
    (deriv (actualFirstReferencePredictorGerm432 N cutN Ucopy D q) 0*
      star (actualFirstReferencePredictorMatrix432 N cutN Ucopy D)) a

/-- Actual MID complete reference predictor read set lifts to full
physical hard halves; same stored link, not abstract independent
coordinate. Every derivative direction outside is exactly zero
on these true input reads. -/
theorem actualFirstMIDInputDerivativeCompleteOutside432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:FineCol N)
    (hq:q.1∉actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis):
    ∀e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis,
      ∀c,actualFirstMIDInputDerivative432 N cutN Ucopy q (e,c)=0:=by
  classical
  intro e he c
  let mid:CoarseLink N:=(siteEquiv N cutN e.1,e.2)
  have hm:mid∈actualFirstPredictorMidPhysicalReads432 N cutN D.rootL D.rootR D.lift
      (actualFirstReferenceConnectorReads432 N D.rootL L J D.axis):=by
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩
  apply actualFirstMIDInputDerivativeOutside432 N cutN Ucopy q e c
  · intro hs
    apply hq
    rw [hs]
    exact actualFirstNoisePotential_first432 N _ mid hm
  · intro hs
    apply hq
    rw [hs]
    exact actualFirstNoisePotential_second432 N _ mid hm

/-- Exact reference dQ outside hzero from actual finite physical
derivative formula. The constructed first germ is constant here;
it is not necessary to extend actual nonlinear protected branch
globally, only identify its derivative locally with this germ. -/
theorem actualFirstReferenceDQValueOutside432
    (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(q:FineCol N)
    (hq:q.1∉actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis):
    actualFirstReferenceDQValue432 N cutN Ucopy D a q=0:=by
  classical
  let Ubar:=sourceConfig N cutN (Paper.fermionLinks Ucopy)
  let b:=actualFirstMIDInputDerivative432 N cutN Ucopy q
  have hb:=actualFirstMIDInputDerivativeCompleteOutside432 N cutN Ucopy D q hq
  have hbL:∀e∈actualFrameFullReadLinks (actualOrderedFrameTable D.rootL D.lift D.σL),
      ∀c,b (e,c)=0:=by
    intro e he c
    exact hb e (Finset.mem_union_left _ (Finset.mem_union_left _
      (actualFirstChosenFrameReads_subset432 D.rootL D.lift D.σL he))) c
  have hbR:∀e∈actualFrameFullReadLinks (actualOrderedFrameTable D.rootR D.lift D.σR),
      ∀c,b (e,c)=0:=by
    intro e he c
    exact hb e (Finset.mem_union_left _ (Finset.mem_union_right _
      (actualFirstChosenFrameReads_subset432 D.rootR D.lift D.σR he))) c
  have hL:=actualFirstReferenceFrameVelocityOutside432 N Ubar
    (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b hbL
  have hR:=actualFirstReferenceFrameVelocityOutside432 N Ubar
    (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b hbR
  have hconst:(actualFirstReferencePredictorGerm432 N cutN Ucopy D q)=
      fun _=>actualFirstReferencePredictorMatrix432 N cutN Ucopy D:=by
    funext t
    dsimp [actualFirstReferencePredictorGerm432,actualFirstReferencePredictorMatrix432,
      Ubar,b] at hL hR ⊢
    rw [hL,hR]
    simp only [smul_zero,add_zero]
    congr 1
    apply actualFirstProtectedConnectorMeanReadEq432
    · intro d e he c
      simp [hb e (Finset.mem_union_left _ (Finset.mem_union_left _
        (actualAllOrderPreliminaryLinkMem D.rootL D.lift (D.member d) D.σL e he))) c]
    · intro d e he c
      rw [actualReverseRouteReadList] at he
      have hf:=actualAllOrderPreliminaryLinkMem D.rootR D.lift (D.member d) D.σR e
        (by simpa using he)
      simp [hb e (Finset.mem_union_left _ (Finset.mem_union_right _ hf)) c]
    · intro d e he c
      simp [hb e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr he⟩)) c]
  unfold actualFirstReferenceDQValue432
  rw [hconst]
  simp <;> fin_cases a <;> simp [colorCoeff]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDInputDerivativeOutside432
#print axioms Step17Source.Occupied.HardTwo.actualFirstReferenceFrameVelocityOutside432
#print axioms Step17Source.Occupied.HardTwo.actualFirstReferenceDQValueOutside432
