import ActualOldNativeGraphAlignedFineReadCore432
import OriginalActualRepairPathCompatibility851
import OriginalActualNativeAdditiveAxialCurl851
/-! Exact first corrected W1 weak common-reference cap, using the
same raw MID outer undo for both fields and actual soft centered
copy of the repaired coarse field. Rebind only original numerical
proof bodies, not duplicate canonical CellComplex/gaugeFrame defs. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualFirstNativeGaugePlaquetteChord432(g:Site n → SU2) (U:Config n) (x:Site n) (i j:Fin 4):
    chord (plaquetteGroup (gaugeFrame g U) x i j)=chord (plaquetteGroup U x i j) := by
  have he:plaquetteGroup (gaugeFrame g U) x i j=g x*plaquetteGroup U x i j*(g x)⁻¹ := by
    simp only [gaugeFrame,plaquetteGroup]
    rw [advance_comm x j i]
    group
  rw [he,chordConj]
theorem actualFirstNativeCommonGaugeRelativeChord432 (g:Site n → SU2) (A B:Config n) (e:Link n):
 chord (gaugeFrame g A e*(gaugeFrame g B e)⁻¹)=chord (A e*(B e)⁻¹) := by
 have he:gaugeFrame g A e*(gaugeFrame g B e)⁻¹=g e.1*(A e*(B e)⁻¹)*(g e.1)⁻¹ := by unfold gaugeFrame;group
 rw [he,chordConj]
theorem actualFirstNativeCommonClipRelative432 (g:Site n → SU2) (A B:Config n) (d0:ℝ) (hd:0≤d0)
 (χ:ℝ → ℝ) (hχ:∀s,0≤χ s∧χ s≤1) (e:Link n):
 chord (gaugeFrame g (clippedField A B d0 χ) e*(gaugeFrame g B e)⁻¹)≤2*d0 := by
 rw [actualFirstNativeCommonGaugeRelativeChord432]
 unfold clippedField
 rw [mul_assoc,mul_inv_cancel,mul_one]
 exact compactClipCap _ _ hd _ hχ
theorem actualFirstNativeCommonPhysicalParentAdvance432 (L:ℕ) (hn:n=L*m) (x:Site n) (j:Fin 4):
    physicalParent (m := m) L (advance x j)=
      if crosses L x j then advance (physicalParent (m := m) L x) j
      else physicalParent (m := m) L x := by
  classical
  apply siteCoordInjective
  intro i
  have hp := parentAdvance (m := m) L hn x j i
  unfold physicalParent
  rw [fromNativeSiteCoord,hp]
  by_cases h:crosses L x j
  · simp only [h,if_true,and_true,coordAdvance]
    by_cases he:j=i
    · simp [he,fromNativeSiteCoord,Fin.val_add,ZMod.natCast_mod]
    · simp [he,fromNativeSiteCoord]
  · simp [h,fromNativeSiteCoord]
theorem actualFirstNativeCommonReplicaPlaquette432(L:ℕ) (hn:n=L*m) (U:Config m) (x:Site n)
    (j i:Fin 4) (hji:j≠i):
    plaquetteGroup (centeredReplica L U) x j i =
      if crosses L x j ∧ crosses L x i then plaquetteGroup U (physicalParent L x) j i else 1 := by
  classical
  unfold plaquetteGroup centeredReplica
  simp only [crossesOther L x j i hji,crossesOther L x i j hji.symm,
    actualFirstNativeCommonPhysicalParentAdvance432 L hn]
  by_cases hj:crosses L x j <;> by_cases hi:crosses L x i <;> simp [hj,hi]

theorem actualFirstNativeReplicaPlaquetteCap432(L:ℕ) (hn:n=L*m) (U:Config m)
    (η:ℝ) (hη:0≤η) (hSmall:∀ x j i,chord (plaquetteGroup U x j i)≤η)
    (x:Site n) (j i:Fin 4):
    chord (plaquetteGroup (centeredReplica L U) x j i)≤η := by
  have hOne:chord (1:SU2)=0 := by
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  by_cases he:j=i
  · subst i
    unfold plaquetteGroup
    rw [show centeredReplica L U (x,j)*centeredReplica L U (advance x j,j)*
        (centeredReplica L U (advance x j,j))⁻¹*(centeredReplica L U (x,j))⁻¹=1 by group,hOne]
    exact hη
  · rw [actualFirstNativeCommonReplicaPlaquette432 L hn U x j i he]
    split_ifs with h
    · exact hSmall _ _ _
    · simpa [hOne] using hη

/-- Exact four stored physical plaquette factors, two inverse reads.
Actual relative link interpolation costs four times its true chord
radius; no volume or winding assumption. -/
theorem actualFirstNativePlaquettePerturb432(A B:Config n) (δ η:ℝ)
    (hRel:∀ e,chord (A e*(B e)⁻¹)≤δ)
    (hB:∀ x j i,chord (plaquetteGroup B x j i)≤η)
    (x:Site n) (j i:Fin 4):
    chord (plaquetteGroup A x j i)≤η+4*δ := by
  let e1:Link n := (x,j)
  let e2:Link n := (advance x j,i)
  let e3:Link n := (advance x i,j)
  let e4:Link n := (x,i)
  let a1 := A e1
  let a2 := A e2
  let a3 := (A e3)⁻¹
  let a4 := (A e4)⁻¹
  let b1 := B e1
  let b2 := B e2
  let b3 := (B e3)⁻¹
  let b4 := (B e4)⁻¹
  have h1:chord (a1*b1⁻¹)≤δ := hRel e1
  have h2:chord (a2*b2⁻¹)≤δ := hRel e2
  have h3:chord (a3*b3⁻¹)≤δ := by dsimp [a3,b3];rw [relativeChordInv];exact hRel e3
  have h4:chord (a4*b4⁻¹)≤δ := by dsimp [a4,b4];rw [relativeChordInv];exact hRel e4
  have h12 := relativeChordMul a1 a2 b1 b2
  have h123 := relativeChordMul (a1*a2) a3 (b1*b2) b3
  have h1234 := relativeChordMul (a1*a2*a3) a4 (b1*b2*b3) b4
  have hP:chord (plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹)≤4*δ := by
    change chord ((a1*a2*a3*a4)*(b1*b2*b3*b4)⁻¹)≤4*δ
    linarith
  have hAB:plaquetteGroup A x j i=
      (plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹)*plaquetteGroup B x j i := by group
  have hh := nativeChordMul (plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹) (plaquetteGroup B x j i)
  have he:(plaquetteGroup A x j i*(plaquetteGroup B x j i)⁻¹)*plaquetteGroup B x j i=plaquetteGroup A x j i := hAB.symm
  rw [he] at hh
  linarith [hB x j i]


theorem actualFirstNativeAlignedPairCommonRawReferenceCap432
    (L:ℕ) (hn:n=L*m) (Ustar:Config m) (Vr Vs:Config n)
    (forest:ActualAuxiliaryForestPaths n) (d0 η:ℝ) (hd:0≤d0) (hη:0≤η)
    (χ:ℝ → ℝ) (hχ:∀s,0≤χ s∧χ s≤1)
    (hU:∀x i j,chord (plaquetteGroup Ustar x i j)≤η):
    (∀x i j,chord (plaquetteGroup (actualOldNativeGraphAlignedFine432 L Ustar Vr Vs forest d0 χ) x i j)≤η+8*d0)∧
    (∀x i j,chord (plaquetteGroup (actualOldNativeGraphAlignedFine432 L Ustar Vr Vr forest d0 χ) x i j)≤η+8*d0) := by
  let g := fun x=>(signedTransport Vr (forest.root x) (forest.route x))⁻¹
  let gs := fun x=>(signedTransport Vs (forest.root x) (forest.route x))⁻¹
  let C:Config n := gaugeFrame g (centeredReplica L Ustar)
  have hC:∀x i j,chord (plaquetteGroup C x i j)≤η := by
    intro x i j
    unfold C
    rw [actualFirstNativeGaugePlaquetteChord432]
    exact actualFirstNativeReplicaPlaquetteCap432 L hn Ustar η hη hU x i j
  have hVf:∀e,chord (actualOldNativeGraphAlignedFine432 L Ustar Vr Vs forest d0 χ e*(C e)⁻¹)≤2*d0 := by
    intro e
    change chord (gaugeFrame g (clippedField (gaugeFrame (fun x=>(gs x)⁻¹) Vs) (centeredReplica L Ustar) d0 χ) e*
      (gaugeFrame g (centeredReplica L Ustar) e)⁻¹)≤_
    exact actualFirstNativeCommonClipRelative432 _ _ _ _ hd _ hχ e
  have hVc:∀e,chord (actualOldNativeGraphAlignedFine432 L Ustar Vr Vr forest d0 χ e*(C e)⁻¹)≤2*d0 := by
    intro e
    change chord (gaugeFrame g (clippedField (gaugeFrame (fun x=>(g x)⁻¹) Vr) (centeredReplica L Ustar) d0 χ) e*
      (gaugeFrame g (centeredReplica L Ustar) e)⁻¹)≤_
    exact actualFirstNativeCommonClipRelative432 _ _ _ _ hd _ hχ e
  constructor <;> intro x i j
  · have h := actualFirstNativePlaquettePerturb432 _ C (2*d0) η hVf hC x i j
    linarith
  · have h := actualFirstNativePlaquettePerturb432 _ C (2*d0) η hVc hC x i j
    linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAlignedPairCommonRawReferenceCap432
