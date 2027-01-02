
import ActualOldNativeFirstW1CommonPureGaugeCap432
import ActualOldNativeOriginalGeneratedReferenceCap432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- The literal copied fine plaquette is either the actual coarse
plaquette or the identity. Preserve the crossing predicate even M=1;
the old duplicate ReplicaPlaquette definitions are not imported. -/
theorem actualOldNativeCommonReplicaPlaquette432(L:ℕ)(hn:n=L*m)(U:Config m)(x:Site n)
    (j i:Fin 4)(hji:j≠i):
    plaquetteGroup (centeredReplica L U) x j i =
      if crosses L x j ∧ crosses L x i then plaquetteGroup U (physicalParent L x) j i else 1:=by
  classical
  unfold plaquetteGroup centeredReplica
  simp only [crossesOther L x j i hji,crossesOther L x i j hji.symm,
    actualOldNativeCommonPhysicalParentAdvance432 L hn]
  by_cases hj:crosses L x j <;> by_cases hi:crosses L x i <;> simp [hj,hi]

theorem actualOldNativeReplicaPlaquetteCap432(L:ℕ)(hn:n=L*m)(U:Config m)
    (η:ℝ)(hη:0≤η)(hSmall:∀ x j i,chord (plaquetteGroup U x j i)≤η)
    (x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (centeredReplica L U) x j i)≤η:=by
  have hOne:chord (1:SU2)=0:=by
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  by_cases he:j=i
  · subst i
    unfold plaquetteGroup
    rw [show centeredReplica L U (x,j)*centeredReplica L U (advance x j,j)*
        (centeredReplica L U (advance x j,j))⁻¹*(centeredReplica L U (x,j))⁻¹=1 by group,hOne]
    exact hη
  · rw [actualOldNativeCommonReplicaPlaquette432 L hn U x j i he]
    split_ifs with h
    · exact hSmall _ _ _
    · simpa [hOne] using hη

/-- Exact four stored physical plaquette factors, two inverse reads.
Actual relative link interpolation costs four times its true chord
radius; no volume or winding assumption. -/
theorem actualOldNativePlaquettePerturb432(A B:Config n)(δ η:ℝ)
    (hRel:∀ e,chord (A e*(B e)⁻¹)≤δ)
    (hB:∀ x j i,chord (plaquetteGroup B x j i)≤η)
    (x:Site n)(j i:Fin 4):
    chord (plaquetteGroup A x j i)≤η+4*δ:=by
  let e1:Link n:=(x,j)
  let e2:Link n:=(advance x j,i)
  let e3:Link n:=(advance x i,j)
  let e4:Link n:=(x,i)
  let a1:=A e1
  let a2:=A e2
  let a3:=(A e3)⁻¹
  let a4:=(A e4)⁻¹
  let b1:=B e1
  let b2:=B e2
  let b3:=(B e3)⁻¹
  let b4:=(B e4)⁻¹
  have h1:chord (a1*b1⁻¹)≤δ:=hRel e1
  have h2:chord (a2*b2⁻¹)≤δ:=hRel e2
  have h3:chord (a3*b3⁻¹)≤δ:=by dsimp [a3,b3];rw [relativeChordInv];exact hRel e3
  have h4:chord (a4*b4⁻¹)≤δ:=by dsimp [a4,b4];rw [relativeChordInv];exact hRel e4
  have h12:=relativeChordMul a1 a2 b1 b2
  have h123:=relativeChordMul (a1*a2) a3 (b1*b2) b3
  have h1234:=relativeChordMul (a1*a2*a3) a4 (b1*b2*b3) b4
  have hP:chord (plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹)≤4*δ:=by
    change chord ((a1*a2*a3*a4)*(b1*b2*b3*b4)⁻¹)≤4*δ
    linarith
  have hAB:plaquetteGroup A x j i=
      (plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹)*plaquetteGroup B x j i:=by group
  have hh:=nativeChordMul (plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹) (plaquetteGroup B x j i)
  have he:(plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹)*plaquetteGroup B x j i=plaquetteGroup A x j i:=hAB.symm
  rw [he] at hh
  linarith [hB x j i]

namespace ActualOldNativeAlignedScheduledRepair432
variable {FineCell CoarseCell:Type}(R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)

/-- Exact uniform weak cap of the actual copied common reference in
the ORIGINAL raw fine undo frame, following actual coarse repair. -/
theorem commonRawReferencePlaquetteCap432(U:Config n)(η:ℝ)(hη:0≤η)
    (hUstar:∀ x j i,chord (plaquetteGroup (R.pair U).Ustar x j i)≤η)
    (x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (R.commonRawReference432 U) x j i)≤η:=by
  unfold commonRawReference432
  rw [gaugeFramePlaquetteChord]
  exact actualOldNativeReplicaPlaquetteCap432 R.L R.hNM (R.pair U).Ustar η hη hUstar x j i

/-- Both actual fine columns, DISTINCT physical fields, are weak
after the same compact clip against the same actual repaired coarse
reference. This is the precise original spectral gap admission:
the fine chord price is η+8d0, not η. -/
theorem actualAlignedFineAndRawColumnPlaquetteCap432(U:Config n)(η:ℝ)(hη:0≤η)
    (hd:0≤R.d0)(hχ:∀ s,0≤R.χ s∧R.χ s≤1)
    (hUstar:∀ x j i,chord (plaquetteGroup (R.pair U).Ustar x j i)≤η):
    (∀ x j i,chord (plaquetteGroup (R.pair U).Vf x j i)≤η+8*R.d0)∧
    (∀ x j i,chord (plaquetteGroup (R.pair U).Vcolumn x j i)≤η+8*R.d0):=by
  constructor <;> intro x j i
  · have hh:=actualOldNativePlaquettePerturb432 (R.pair U).Vf (R.commonRawReference432 U)
      (2*R.d0) η (R.commonRawReferenceVfCap432 U hd hχ) (R.commonRawReferencePlaquetteCap432 U η hη hUstar) x j i
    linarith
  · have hh:=actualOldNativePlaquettePerturb432 (R.pair U).Vcolumn (R.commonRawReference432 U)
      (2*R.d0) η (R.commonRawReferenceVcolumnCap432 U hd hχ) (R.commonRawReferencePlaquetteCap432 U η hη hUstar) x j i
    linarith
end ActualOldNativeAlignedScheduledRepair432
#print axioms actualOldNativeCommonReplicaPlaquette432
#print axioms actualOldNativePlaquettePerturb432
#print axioms ActualOldNativeAlignedScheduledRepair432.actualAlignedFineAndRawColumnPlaquetteCap432
end
end Step17Source.Occupied.Marked
