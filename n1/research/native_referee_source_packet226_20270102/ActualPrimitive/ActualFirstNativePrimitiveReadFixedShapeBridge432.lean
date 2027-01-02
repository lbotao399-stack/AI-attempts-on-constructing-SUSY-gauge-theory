import ActualOldNativeFirstPathShapes432
import ActualOldNativePhysicalWickTransportAgreement432
import ActualOldNativeBandProjectionRead432
import ActualOldNativeBareInitialCutColorProjectionRead432
import ActualOldNativeCompressionGramCorrectorRead432
import ActualOldNativeCompressionGroupedResidualRead432
import ActualOldNativeFirstPhysicalSharpCoeffMeasurable432
/-! Exact coefficient-read certificates and canonical fixed physical
path shape use the same occurrence equivalences. Forgetting only
the conditional coefficient proof commutes with literal countable
constructors; this supplies canonical flat comparison compatibility,
not a fitted independent shape. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}{agree:Read→Prop}
namespace ActualOldNativeFixedCountableShape432
theorem actualFirstFixedShape_ext432 {A B:ActualCountableColorPath I J Read}
    {h k:ActualOldNativeFixedCountableShape432 A B}
    (hs:h.shape=k.shape):h=k:=by
  cases h
  cases k
  cases hs
  rfl
theorem actualFirstFromReadRefl432(A:ActualCountableColorPath I J Read):
    fromReadAgreement (ActualCountablePathReadAgreement432.refl (agree:=agree) A)=refl A:=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadMul432{A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (h:ActualCountablePathReadAgreement432 A A' agree)(k:ActualCountablePathReadAgreement432 B B' agree):
    fromReadAgreement (h.mul k)=(fromReadAgreement h).mul (fromReadAgreement k):=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadAdd432{A A' B B':ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A A' agree)(k:ActualCountablePathReadAgreement432 B B' agree):
    fromReadAgreement (h.add k)=(fromReadAgreement h).add (fromReadAgreement k):=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadScale432{A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree)(z:ℂ):
    fromReadAgreement (h.scale z)=(fromReadAgreement h).scale z z:=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadAdj432{A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    fromReadAgreement h.adj=(fromReadAgreement h).adj:=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadPow432[DecidableEq I]{A B:ActualCountableColorPath I I Read}
    (h:ActualCountablePathReadAgreement432 A B agree)(k:ℕ):
    fromReadAgreement (h.pow k)=(fromReadAgreement h).pow k:=by
  induction k with
  | zero=>exact actualFirstFromReadRefl432 _
  | succ k ih=>
    change fromReadAgreement (h.mul (h.pow k))=(fromReadAgreement h).mul ((fromReadAgreement h).pow k)
    rw [actualFirstFromReadMul432,ih]
theorem actualFirstFromReadSeries432{A B:ℕ→ActualCountableColorPath I J Read}
    (h:∀k,ActualCountablePathReadAgreement432 (A k) (B k) agree)(c:ℕ→ℂ):
    fromReadAgreement (ActualCountablePathReadAgreement432.series c h)=
      series c c (fun k=>fromReadAgreement (h k)):=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadCast432{A B A' B':ActualCountableColorPath I J Read}
    (hA:A=A')(hB:B=B')
    (u:ActualCountablePathReadAgreement432 A B agree)(v:ActualOldNativeFixedCountableShape432 A B)
    (h:fromReadAgreement u=v)
    (e:ActualCountablePathReadAgreement432 A B agree=ActualCountablePathReadAgreement432 A' B' agree)
    (f:ActualOldNativeFixedCountableShape432 A B=ActualOldNativeFixedCountableShape432 A' B'):
    fromReadAgreement (cast e u)=cast f v:=by
  subst A'
  subst B'
  simpa only [cast_eq] using h
end ActualOldNativeFixedCountableShape432
open ActualOldNativeFixedCountableShape432
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualFirstFromReadAF432
    {A B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    (h:ActualCountablePathReadAgreement432 A B agree)(z:ℂ):
    fromReadAgreement (actualOldNativeColorAFRead432 h z)=actualOldNativeAFShape432 (fromReadAgreement h) z z:=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadAG432
    {A B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    (h:ActualCountablePathReadAgreement432 A B agree)(z:ℂ):
    fromReadAgreement (actualOldNativeColorAGRead432 h z)=actualOldNativeAGShape432 (fromReadAgreement h) z z:=by
  apply actualFirstFixedShape_ext432
  rfl

theorem actualFirstNativeSmoothReadFixedShape432(L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    fromReadAgreement (actualOldNativeSmoothReadAgreement432 L hL hn U V cut rm a h)=
      actualOldNativeSmoothColumnShape432 L hL hn U V cut rm a:=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstNativeBandReadFixedShape432(F:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    fromReadAgreement (actualOldNativeBandProjectionRead432 F U V cut η K rm stride a h)=
      actualOldNativeBandProjectionShape432 F F U V cut η K rm stride a:=by
  unfold actualOldNativeBandProjectionRead432 actualOldNativeBandProjectionShape432 actualOldNativeBandProjection432
  simp only [actualFirstFromReadScale432,actualFirstFromReadAdd432,actualFirstFromReadRefl432,
    actualFirstFromReadMul432,actualFirstFromReadSeries432,actualFirstFromReadPow432]
  rfl
theorem actualFirstNativeCorrectorReadFixedShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U V:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    fromReadAgreement (actualOldNativeCompressionCorrectorRead432 W L hW hL hn ζ U V cut rm a h)=
      actualOldNativeCorrectorShape432 W L hW hL hn ζ ζ U V cut rm a:=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstNativeBareProjectionReadFixedShape432(cut:NativeSite n)(U V:Config n)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(h:∀e,(∀r∈rm e,agree r)→U e=V e):
    fromReadAgreement (actualOldNativeBareInitialCutColorProjectionRead432 cut U V rm stride a h)=
      actualOldNativeBareProjectionShape432 cut U V rm stride a:=by
  -- Both exact original branch constructions use the same nested j,r
  -- series, finite k test, and power-shape occurrence equivalences.
  unfold actualOldNativeBareInitialCutColorProjectionRead432 actualOldNativeBareProjectionShape432 actualOldNativeBareInitialCutColorProjectionBank432
  dsimp only
  simp only [id_eq,actualFirstFromReadScale432,actualFirstFromReadAdd432,actualFirstFromReadRefl432,
    actualFirstFromReadMul432,actualFirstFromReadSeries432,actualFirstFromReadPow432]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  funext j
  congr 1
  funext r
  by_cases hr:r<actualOldNativeBareBlockLength432
  · simp [hr]
    apply actualFirstFromReadCast432 (if_pos hr).symm (if_pos hr).symm
    rw [actualFirstFromReadMul432,actualFirstFromReadPow432,actualFirstFromReadPow432]
    rfl
  · simp [hr]
    apply actualFirstFromReadCast432 (if_neg hr).symm (if_neg hr).symm
    exact actualFirstFromReadRefl432 _

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSmoothReadFixedShape432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeBandReadFixedShape432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeCorrectorReadFixedShape432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeBareProjectionReadFixedShape432
