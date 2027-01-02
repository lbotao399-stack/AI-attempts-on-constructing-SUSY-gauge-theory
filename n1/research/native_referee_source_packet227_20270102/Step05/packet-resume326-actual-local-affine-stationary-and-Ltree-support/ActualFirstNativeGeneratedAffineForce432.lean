import ActualFirstNativeAffineSoftStrikeReach432
import ActualFirstNativeAffineFineStrikeReach432
import ActualFirstNativeGeneratedGaugeField432
import ActualFirstGeneratedNativeHtreeFloor432

/-! Genuine first local constant-curvature affine source in the actual
permitted generated gauge. All original E1 fine and signed noise
strike rows are accounted for by the literal physical nonzero-link
support. Actual gauge correction preserves E1 exactly. No separate
noise or Wilson forcing assumptions. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeGeneratedAffineForce432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (hodd:L%2=1)(Ppatch Pmid Praw Pcoarse R Y:ℕ)
    (hPraw:2*Praw<(N*2).val)(hPcoarse:2*Pcoarse<M.val)
    (hBox:2*Pmid+3≤Praw)(hCbox:Y+1≤Pcoarse)(hLocal:L*Y+L+9*Ppatch≤Pmid)
    (hFine:R+2≤Praw)(hSoft:4*R+2*(4*Ppatch+8*Ppatch+2*L)+1≤Y)
    (hPatch:∀h x j,|(S h).lift x j|≤(Ppatch:ℤ))
    (hMean:∀h j,∑x:I,((S h).lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ)(H:ActualFirstNativePotential432 (N*2).val)
    (hStrike:∀q:Link (N*2).val,∀c:Fin 3,H (q,c)≠0→∃d:LiftVector,(∀j,|d j|≤(R:ℤ)) ∧
      q.1=endSigned (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d)):
    (∑r:ActualFirstNativeUncutRow432 N M,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 r*
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
       (actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag
         (actualFirstNativeRawAffineField432 N cutF cutN L Praw b))
       (actualFirstNativeCoarseAffineField432 M Pcoarse b) r)=0:=by
  rw [actualFirstNativeGeneratedGaugeE1Read432]
  apply actualFirstNativeAffineStationaryForce432 N M L J hL hNM cutF cutN S hodd Ppatch Pmid Praw Pcoarse Y
    hPraw hPcoarse hBox hCbox hLocal hPatch hMean b hdiag hskew κ H
  · intro c x f hx
    obtain ⟨d,hd,he⟩:=actualFirstNativeAffineFineStrikeReach432
       (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) R
       (fun e=>H (e,c)) (fun e h=>hStrike e c h) x _ _ hx
    exact ⟨d,fun j=>(hd j).trans (by omega),he⟩
  · intro p hp
    obtain ⟨y,hy,he⟩:=actualFirstNativeAffineSoftStrikeReach432 N M L J hL hNM cutF cutN S Ppatch R hPatch κ H hStrike p.1 p.2.1 p.2.2 hp
    exact ⟨y,fun j=>(hy j).trans (by exact_mod_cast hSoft),he⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGeneratedAffineForce432
