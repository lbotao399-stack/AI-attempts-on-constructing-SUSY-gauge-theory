import ActualFirstNativeGeneratedStationaryNormal432
import ActualFirstNativeGeneratedAffineForce432
import ActualFirstNativeUncutLtreeSupport432

/-! Actual local generated affine force as zero of the same finite
normal residual at each actual in-box active stored column. No
independent residual fit: exact original Ltree unit column and true
physical E1 force, computed on actual generated gauge representative. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeLocalGeneratedNormalZero432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (hodd:L%2=1)(Ppatch Pmid Praw Pcoarse R Y:ℕ)
    (hPraw:2*Praw<(N*2).val)(hPcoarse:2*Pcoarse<M.val)
    (hBox:2*Pmid+3≤Praw)(hCbox:Y+1≤Pcoarse)(hLocal:L*Y+L+9*Ppatch≤Pmid)
    (hFine:R+2≤Praw)(hSoft:4*R+2*(4*Ppatch+8*Ppatch+2*L)+1≤Y)
    (hPatch:∀h x j,|(S h).lift x j|≤(Ppatch:ℤ))
    (hMean:∀h j,∑x:I,((S h).lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let Ag:=actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag
       (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
    let B:=actualFirstNativeCoarseAffineField432 M Pcoarse b
    let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
    ∀ j:↥(actualFirstNativeTreeActive432 N F),
      (∃d:LiftVector,(∀i,|d i|≤(R:ℤ))∧j.val.1.1=endSigned
        (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d))→
      (actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F*ᵥ(fun i=>Ag i.val)+
         Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B)) j=0:=by
  classical
  intro F Ag B Ltree j hj
  have hA:=actualFirstNativeGeneratedActiveRepresentation432 N M L hL hNM cutF cutN hardTag midTag
      (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
  have hn:=congrFun (actualFirstNativeActiveNormalResidual432 N M L J hL hNM cutF cutN S κ F (fun i=>Ag i.val) B) j
  change (Ltreeᵀ*ᵥ( actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F (fun i=>Ag i.val)) B)) j=_ at hn
  change actualFirstNativeTreeExtend432 N F (fun i=>Ag i.val)=Ag at hA
  rw [hA] at hn
  rw [←hn]
  let H:=actualFirstNativeTreeExtend432 N F (Pi.single j 1)
  have hf:∀q:Link (N*2).val,∀c:Fin 3,H (q,c)≠0→∃d:LiftVector,(∀i,|d i|≤(R:ℤ))∧q.1=endSigned
      (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d):=by
    intro q c hq
    have he:(q,c)=j.val:=by
      by_contra hh
      apply hq
      exact (actualFirstNativeTreeExtendUnit432 N F j (q,c)).trans (if_neg hh)
    obtain ⟨d,hd,he'⟩:=hj
    exact ⟨d,hd,(congrArg (fun v:Link (N*2).val×Fin 3=>v.1.1) he).trans he'⟩
  change (∑r:ActualFirstNativeUncutRow432 N M,actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 r*
    actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ Ag B r)=0
  exact actualFirstNativeGeneratedAffineForce432 N M L J hL hNM cutF cutN S hardTag midTag hodd Ppatch Pmid Praw Pcoarse R Y
    hPraw hPcoarse hBox hCbox hLocal hFine hSoft hPatch hMean b hdiag hskew κ H hf
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeLocalGeneratedNormalZero432
