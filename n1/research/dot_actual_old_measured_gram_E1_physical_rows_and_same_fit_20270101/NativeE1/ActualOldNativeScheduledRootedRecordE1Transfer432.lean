import ActualOldNativeScheduledDirectE1Transfer432
import ActualOldNativeRootedPhysicalNoiseRebind432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Same true shared translated old protected record. The rooted
linear connector action is literal here, without arbitrary φ or
modal amplitudes. The actual differentiated DQ action and the
same physical record population are separate proved-source rebindings. -/
theorem actualOldNativeScheduledRootedRecordE1Transfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hNM:N.val=step.L*M.val)
    (G:ActualOldSharedRootRecords432 (I:=I) (J:=step.J) step.hL hNM)
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let e:InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℂ:=fun r=>match r with
      | .inl f=>actualOldNativeFlatJCurvature432 S row.σfine row.cdfine row.fineRoot
        (actualOldNativeComplexCurl432 (fun x i=>(A x i:ℂ))) f
      | .inr q=>(Real.sqrt step.κ:ℂ)*((B0 q.1.1 (q.1.2,q.2):ℂ)-
        (actualFirstRecordRootedBondLinear432 (G.D q.1.1 q.1.2)
          (fun r=>A r.1 (r.2,q.2)):ℂ))
    let E:=actualOldNativeFlatJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeComplexCurl432 (fun y i=>(B0 y i:ℂ)))
    actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose e=E:=by
  dsimp only
  have he:(fun r:InputRow (RegisteredFace N.val) (RegisteredBond M.val)=>match r with
      | .inl f=>actualOldNativeFlatJCurvature432 (actualOldDiagonalHistory432 steps)
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D).σfine
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D).cdfine
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D).fineRoot
        (actualOldNativeComplexCurl432 (fun x i=>(A x i:ℂ))) f
      | .inr q=>(Real.sqrt step.κ:ℂ)*((B0 q.1.1 (q.1.2,q.2):ℂ)-
        (actualFirstRecordRootedBondLinear432 (G.D q.1.1 q.1.2)
          (fun r=>A r.1 (r.2,q.2)):ℂ)))=
      (fun r=>match r with
      | .inl f=>actualOldNativeFlatJCurvature432 (actualOldDiagonalHistory432 steps)
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D).σfine
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D).cdfine
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D).fineRoot
        (actualOldNativeComplexCurl432 (fun x i=>(A x i:ℂ))) f
      | .inr q=>actualOldNativeFlatNoise432 step hNM (fun x i=>(A x i:ℂ)) (fun y i=>(B0 y i:ℂ))
        (actualOldNativeRecordColorPotential432 step hNM G A) q):=by
    funext r
    cases r with
    | inl f=>rfl
    | inr q=>exact actualOldNativeRootedPhysicalNoise432 step hNM G A B0 q
  rw [he]
  exact actualOldNativeScheduledDirectE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM (fun x i=>(A x i:ℂ)) (fun y i=>(B0 y i:ℂ))
    (actualOldNativeRecordColorPotential432 step hNM G A)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRootedRecordE1Transfer432
