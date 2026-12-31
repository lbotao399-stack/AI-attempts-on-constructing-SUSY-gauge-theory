# Actual first pull and affine offset finite read agreement (T12 direct next leaf)

This extends ActualNegativeSelectorPhysicalReads432-source-dec31.md at 11:04, not another ratio estimate. Exact source-only path bank ActualPhysicalRowMatrixRegistration432.lean (packet203, root pinned earlier), exact full affine generator ActualCompoundSelectedRowsWindows432.lean. Compiled existing donors b1-native432/OriginalActualSixPhysicalRows851.olean (507728 bytes, source c14787cccf1b43b85cbd811c9d49ad7bd794c4e66892c235c24ff50968141fe9), OriginalActualPhysicalRowPriceBinding851.olean d73ee..., OriginalActualNativeCanonicalLiftPath851.olean (268320), OriginalActualNativeSignedRootedPredictor851.olean (549280), OriginalActualNativeGroupedPathPrice851.olean (actualRouteReads/actualTransportReads; original finite path product locality), OriginalActualNativeOwnerFineCount851.olean (208936, source265ba7db...), OriginalActualStoredFaceSelectorPrice851.olean source0b38c499.... Exact OriginalActualPhysicalFlatSymbolEntry851.lean root pin SHA38c2a9eb1a6d7b3a9a96f1006953f4bc7654ab275c5c04f1465e011428ffe619 in local b1-native432 (not an olean in local searched trees), defines gaugeTransportEntryActualReads from already compiled actualTransportReads; also exact canonical lifted coefficient and prescribed coefficient. ActualPhysicalRowMatrixRegistration432 and ActualCompoundSelectedRowsWindows432 likewise not existing native compiled objects in searched staged b1/independent/first/d01 directories. Thus do not call full registered path client a compiled donor. The minimal finite read local leaf for already compiled Input and Rows can be checked separately; path-bank registrations are exact source and later need compilation.

## 1. Literal copied M_f path locality and final W canonical paths

Use same firstMfLiftOK, firstMnLiftOK, firstCarryColumns as earlier source, retain every admissible lifted label (not one shortest path). Factor the actual copied fine route expression from registeredFirstMf without modifying definition:

~~~lean
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
noncomputable section
variable (N M:ℕ+)

def firstMfActualRoute (step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (R:ℕ)(x:Site (N*2).val)(u:Fin 4→Fin(2*R+1)):List Step :=
  let z:=boundedLiftVector R u
  let px:=siteEquiv (N*2) cutFine x
  let mid:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N px)
  let re:=registeredResidue step.L step.hL mid
  let r:=actualCenteredMidResidue step.L re
  let e:=registeredHardParity N px
  canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ))

def firstMfCopiedReads (step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (R:ℕ)(x:Site (N*2).val)(y:Site M.val):Finset (Link (N*2).val):=by
  classical
  exact (Finset.univ.filter
    (fun u=>firstMfLiftOK N M step cutFine cutN R x y u)).biUnion fun u=>
      (actualRouteReads x (firstMfActualRoute N step cutFine cutN R x u)).toFinset

theorem firstMfCopiedLocal (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (Ubar Vbar:Config (N*2).val)(R:ℕ)(x:Site (N*2).val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (hread:∀e∈firstMfCopiedReads N M step cutFine cutN R x y,Ubar e=Vbar e):
    registeredFirstMf N M h s step cutFine cutN Ubar R x y a b ca cb=
      registeredFirstMf N M h s step cutFine cutN Vbar R x y a b ca cb:=by
  classical
  unfold registeredFirstMf
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  simp only [actualFirstMfPhysicalPath,actualPrescribedGaugePathCoefficient]
  split_ifs with hcell hlen
  · have hu:firstMfLiftOK N M step cutFine cutN R x y u:=⟨hcell,hlen⟩
    have htr:gaugeTransportEntry Ubar x
          (firstMfActualRoute N step cutFine cutN R x u) ca cb=
        gaugeTransportEntry Vbar x
          (firstMfActualRoute N step cutFine cutN R x u) ca cb:=by
      apply gaugeTransportEntryActualReads
      intro e he
      exact hread e (Finset.mem_biUnion.mpr
        ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,List.mem_toFinset.mpr he⟩)
    change _ * gaugeTransportEntry Ubar x
        (firstMfActualRoute N step cutFine cutN R x u) ca cb =
      _ * gaugeTransportEntry Vbar x
        (firstMfActualRoute N step cutFine cutN R x u) ca cb
    rw [htr]
  · rfl
  · rfl

def firstMnFinalReads (step:ActualOrdinaryHistoryStep)(R:ℕ)
    (x y:Site M.val):Finset (Link M.val) :=
  actualCanonicalEntryLinkReads (R/(2*step.L)) x y

theorem firstMnFinalLocal (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W W':Config M.val)(R:ℕ)
    (a:BC (RegisteredBond M.val))(b:CC (RegisteredFace M.val))
    (hread:∀e∈firstMnFinalReads M step R a.1.1 b.1.1,W e=W' e):
    registeredMn S step c W (R/(2*step.L)) a b=
      registeredMn S step c W' (R/(2*step.L)) a b:=by
  unfold registeredMn
  exact actualCanonicalEntryLocal _ W W' _ _ _ _ _ _ _ hread

end
end Step17Source.Occupied.HardTwo
~~~
Here actualCanonicalEntryLocal is exact prior B1-T12 finite canonical read lemma (source, not compiled yet), its only nontrivial donor gaugeTransportEntryActualReads is defined by original compiled actualTransportReads. `split_ifs` may generate impossible duplicated guard branches, use explicit hcell/hlen if needed. For firstMfActualRoute N only (M absent from definition) Lean omits M implicit section variable, so N argument only intended. hcell and hlen exact true registered lift. No path coefficients across different flat symbols or cuts compared.

## 2. Actual carry local read client independent of heavy path bank

Using prior physical mask field-locality and actual Input, the true carry on any requested c has exactly two branches. We can isolate algebra in already compiled Input (not arbitrary row replacement): current X and Y literal actual Inputs with same threshold and same c orientation; direct equality from actual fineGroup/coarseGroup and literal physical scalar. Below the local read conditions are explicitly actual c group/selector/coarse entry from constructed physical paths, not global Rows values.

~~~lean
import ActualNegativeSelectorPhysicalReads432
import OriginalActualPhysicalRowPriceBinding851

noncomputable section
namespace ActualFirstCarryPointRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
local notation "I" => Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)

/-- Literal carry direct branch; c=actual output face, component 0, color. -/
theorem carryDirectReadEq (X Y:I)(q:C)(color:Fin 3)
    (ht:X.tc=Y.tc)(hcd:X.cdc=Y.cdc)
    (hp:X.coarseGroup q=Y.coarseGroup q):
    carry X.eval (q,0,color)=carry Y.eval (q,0,color):=by
  change clamp X.tc (chord(X.coarseGroup q))*
      (Real.sqrt X.cdc * curvature (X.coarseGroup q) color)=
    clamp Y.tc (chord(Y.coarseGroup q))*
      (Real.sqrt Y.cdc * curvature (Y.coarseGroup q) color)
  rw [ht,hcd,hp]

/-- Literal secondary branch, equality of its actual finite transported
    row supplied by actual registered ellc path reads. -/
theorem carrySecondaryReadEq (X Y:I)(q:C)(color:Fin 3)
    (hm:X.eval.maskc q=Y.eval.maskc q)
    (he:X.eval.coarse (q,1,color)=Y.eval.coarse (q,1,color)):
    carry X.eval (q,1,color)=carry Y.eval (q,1,color):=by
  change (if X.eval.maskc q then X.eval.coarse (q,1,color) else 0)=
    (if Y.eval.maskc q then Y.eval.coarse (q,1,color) else 0)
  rw [hm,he]

/-- Only actual potential ellc source columns are included; exact zero
    outside comes from the true lifted cutoff, not numerical cancellation.
    This is the algebraic sum restriction specialized to Input.eval.coarse. -/
theorem coarseSecondarySum (X:I)(q:C)(color:Fin 3)
    (P:Finset (C×Fin 3))
    (hzero:∀u,u∉P→X.ellc (q,color) u=0):
    X.eval.coarse (q,1,color)=
      ∑u∈P,X.ellc (q,color) u * curvature (X.coarseGroup u.1) u.2:=by
  classical
  change (∑u:C×Fin 3,X.ellc (q,color) u *
    curvature (X.coarseGroup u.1) u.2)=_
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  rw [hzero u hu,zero_mul]

end ActualFirstCarryPointRead432
~~~
Note tactic syntax `change` direct/secondary may need `simp only [carry,coarseCarry,Input.eval,physicalRows,faceK,Input.coarseGroup,Fin.zero_eta,if_pos rfl]` if kernel does not reduce decider for 0/1. Simpler `change` already reduces closed Fin2 conditions, original evalFineRow used explicit simp. For coarseSecondarySum direct `change` may need explicit simp [Input.eval,physicalRows,faceK,Input.coarseGroup,Matrix.mulVec,dotProduct] and `simp only [show (1:Fin 2)≠0 by decide, if_false]`. These are exact original definitions; no theorem name assumption.

## 3. Concrete actual full coarse read closure, no unexplained hzero

For registered first X, define
`P_c(q)=Finset.univ.filter (fun u:C×Fin3 => (actualCanonicalLiftLabels (R/(2L)) q.site u.1.site).Nonempty)`.
This is actual ellc candidate (orientations/colors included only as their physical labels). For absent u, native actualCanonicalEntryZeroOutside gives hzero via actual registeredOutEll (already pinned; def exactly actualCanonicalGaugeCoefficient). All nonzero candidates retain path bank independent of actual numerical coefficients; P_c same for X and Y with same geometry and fixed cut. Read bank `coarseSecondaryReads(q)=⋃u∈P_c(q) (actualCanonicalEntryLinkReads R_out q.site u.site ∪ faceReads u.site (orderedFaceAxis u.face 0)(orderedFaceAxis u.face 1))`. Every stored W edge agreement on union yields ellc entry equality by actualCanonicalEntryLocal and source curvature by faceGroupLocal; each term in restricted sum same, hence exact true transported row equality. Include actual coarseMaskReads(q) as separate read union. For direct q include four W faceReads. For any c in firstCarryColumns, actual M_f copied reads or M_n final reads above AND actual c carry reads this union, not only selector endpoints. On out-of-bank c exact firstCarryMZero; after this, firstPullFormula and Finset.sum_congr prove full pull agreement. If comparing different copies, fixed row constants h,s,step,v,flat symbols,cuts must be same; actual Ubar/W field values can vary outside requested union. No equality of globally full M or globally full coarse vector assumed.

## 4. Actual first rawAffineOffset registration

For a=(orientation channel,input row), can use exact `rawAffineOffset N M X w a` (actual selected copied chart from ActualCompoundSelectedRowsWindows432, lines84–91). X(a.channel) = literal registeredFirstInput h s step v cutFine cutN U_copy Ubar W Q R, with actual Q selected on this copied chart. For fine branch component0, D.fine reads own four fine stored edges (actual copied U), same cd; component1, D.fine is actual ell times source curvatures. Candidate exactly P_f(f)=lift labels at physical R nonempty; copied fine ell uses U_copy, NOT Ubar transported M_f. Its read union same-level canonical path + four source faces before sum, as §3 coarse but fine. For noise branch D.noise reads true W bond and Q_b (actual §7.1 full two-end frame/mean predictor, true hard link expansion; prior B1-T12 §8). Compare fixed two completions at physical read bank; Q_b equality from exact actual test/connector support, no independent Q. Both branches subtract true pull already derived. Actual w fixed orientation scalar (sqrt once). Hence rawAffineOffset equal by congruence, no N contribution or scalar full field term. Frozen fold f(a)=offset(a)+∑q L(a,q) frozen(q) over *all* physical argument columns, not used Gaussian patch: outside potential structurally zero. Freeze membership from local seedPresence query and actual tree tests. dF/dQ actual copied predictor jets full support yields L equality for each requested row/col. This then supplies B1-T12 physicalGramLocal/sourceLocal on true patch with all full crossing-row reads, E=A Csym−I finite sum, mean, linear residual and ordered ratio chain. Exact native read-support proof still requires protected actual frame IFT dQ source and all-orientation registration; no new numerical path supplier assumptions. These are the only non-algebraic leaves currently named after the explicit restrictions/locality.

## 5. Concrete first final carry and pull read agreement statement (all true path suppliers exposed)

Use exact firstCarryColumns, firstMfCopiedReads, firstMnFinalReads, and actual canonical read helpers already defined above. This is the target pair of theorems for the full registered source (not independent numerical entry hypotheses):

~~~lean
def firstCoarseEllCandidates (M:ℕ+) (step:ActualOrdinaryHistoryStep) (R:ℕ)
    (q:RegisteredFace M.val):Finset (RegisteredFace M.val×Fin 3):=by
  classical
  exact Finset.univ.filter fun u=>
    (actualCanonicalLiftLabels (R/(2*step.L)) q.1 u.1.1).Nonempty

def firstCoarseEllReads (M:ℕ+) (step:ActualOrdinaryHistoryStep) (R:ℕ)
    (q:RegisteredFace M.val):Finset (Link M.val):=
  (firstCoarseEllCandidates M step R q).biUnion fun u=>
    actualCanonicalEntryLinkReads (R/(2*step.L)) q.1 u.1.1 ∪
    ActualNegativeSelectorPhysicalReads432.faceReads u.1.1
      (orderedFaceAxis u.1.2 0) (orderedFaceAxis u.1.2 1)

def firstOutputMaskReads (M:ℕ+) (v:ActualPhysicalRowScalars)
    (q:RegisteredFace M.val):Finset (Link M.val):=
  (ActualNegativeSelectorRadius432.query v.tc v.rsel registeredFaceDistance q).biUnion
    (fun u=>ActualNegativeSelectorPhysicalReads432.faceReads u.1
      (orderedFaceAxis u.2 0) (orderedFaceAxis u.2 1))

def firstCarryFinalReads (M:ℕ+) (step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(R:ℕ)(c:CC (RegisteredFace M.val)):
    Finset (Link M.val):=
  if c.2.1=0 then ActualNegativeSelectorPhysicalReads432.faceReads c.1.1
    (orderedFaceAxis c.1.2 0) (orderedFaceAxis c.1.2 1)
  else firstOutputMaskReads M v c.1 ∪ firstCoarseEllReads M step R c.1

def firstPullCopiedReads (N M:ℕ+)(step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(R:ℕ)
    (a:InputRow (RegisteredFace (N*2).val) (RegisteredBond M.val)):
    Finset (Link (N*2).val):=
  match a with
  | .inl f=>(firstCarryColumns N M step cutFine cutN R a).biUnion fun c=>
      firstMfCopiedReads N M step cutFine cutN R f.1.1 c.1.1
  | .inr _=>∅

def firstPullFinalReads (N M:ℕ+)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(R:ℕ)
    (a:InputRow (RegisteredFace (N*2).val) (RegisteredBond M.val)):
    Finset (Link M.val):=
  (firstCarryColumns N M step cutFine cutN R a).biUnion fun c=>
    firstCarryFinalReads M step v R c ∪
    match a with
    | .inl _=>∅
    | .inr q=>firstMnFinalReads M step R q.1.1 c.1.1
~~~

The exact `firstCarryFinalLocal` theorem for literal registeredFirstInput values X and X′ (same h,s,step,v,cuts,R; U,U′ arbitrary, Ubar,Ubar′ arbitrary, Q,Q′ arbitrary; W,W′ equal on firstCarryFinalReads M step v R c) concludes carry X.eval c = carry X′.eval c without assuming actual entire coarse vector equality. Proof in full: split c.2.1 by Fin2 cases; direct use faceGroupLocal on the explicitly retained faceReads, and carryDirectReadEq since tc/cdc constant even if unrelated fields differ. Secondary: apply true mask-local proof with query union exactly firstOutputMaskReads (same c.1, t,rsel,d,cx,cμ,cν fixed definitionally in both records). Here one can compare X to record update of X.V by W′, whose maskc is definitionally X′.eval.maskc (even if other field, transport, Q differ). For actual coarse numeric row, coarseSecondarySum on P_c for both records; absent source y has empty lifted candidate ⇒ actualCanonicalEntryZeroOutside on actual registeredOutEll, whose actual symbol unchanged; hence structural hzero. On each y∈P_c, W agreement on its actual canonical path union gives actualCanonicalEntryLocal equality for `X.ellc (c.1,c.2.2) y` and X′ (same actual flat symbol S,step,c and cutoff R_out); source faceGroup equality by four-edge reads. Both terms equal, use Finset.sum_congr. Apply carrySecondaryReadEq. Every coefficient is computed on actual W; no appearance of raw vs copied fine fields anywhere in c carry.

Then exact firstPullLocal statement with X/X′ literal as above (including different U, Q) and ONLY actual Ubar/Ubar′ equal on firstPullCopiedReads and W/W′ equal on firstPullFinalReads, concludes pull X.eval a = pull X′.eval a. Proof: firstPullFormula both; Finset.sum_congr on same literal firstCarryColumns (pure geometry). Each c∈candidate belongs finite union, final firstCarryFinalReads subset by Finset.mem_biUnion/mem_union. Apply firstCarryFinalLocal. For M entry, match a; inl f uses exact firstMfCopiedLocal with same actual candidate path bank (membership in Ubar union); inr q uses firstMnFinalLocal with actual final union. Multiplication and sum equality. U,Q drop out definitionally in M/carry, but matter separately in rawAffineOffset.

Complete raw-affine offset read agreement statement: take X/X′ of same literal chart at channel a.1, same w. Require U/U′ agree on actual selected branch own fine base formation: direct faceReads for component0; secondary at physical radius R use firstCoarseEllCandidates analogue on fine faces and actual canonical same-level ell source (symbol actualHardFineEllPhysical h, R physical fine). Q/Q′ equality on actual noise bond follows prior full §7.1 frame/predictor potential read certificate, and include its W bond. In addition Ubar/W agreements exactly firstPullCopiedReads/firstPullFinalReads. Then rawAffineOffset equal, expanding literal row branch and true pull, no derivative theorem needed for affine offset itself. For full Gram/source, coefficient dF/dQ equality on actual copied common protected chart plus every potential frozen log and true local negative seed query as previous note. This isolates precise actual `firstPullFinalReads` input role relative to source locality; no arbitrary claim on global full numerical row.


Scope: exact analytical source and native-client candidates. Independent Author/B1 peer review of applicable source claims; no full native row registration or gate score credit.
