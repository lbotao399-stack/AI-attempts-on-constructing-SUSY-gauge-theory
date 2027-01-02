import ActualFirstNativeAffineNoiseZeroUltra432
import ActualFirstNativeFineEnergyForceUltra432

/-! Actual hard+soft native affine force on precisely the strata with
contained physical strike reads. Geometry hypotheses are support
containment, not independent Wilson/noise cancellation callbacks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeAffineStationaryForce432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hodd:L%2=1)(Ppatch Pmid Praw Pcoarse Y:ℕ)
    (hPraw:2*Praw<(N*2).val)(hPcoarse:2*Pcoarse<M.val)
    (hBox:2*Pmid+3≤Praw)(hCbox:Y+1≤Pcoarse)(hLocal:L*Y+L+9*Ppatch≤Pmid)
    (hPatch:∀h x j,|(S h).lift x j|≤(Ppatch:ℤ))
    (hMean:∀h j,∑x:I,((S h).lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ)(H:ActualFirstNativePotential432 (N*2).val)
    (hFine:∀c x f,curl (fun e=>H (e,c)) x (orderedFaceAxis f 0) (orderedFaceAxis f 1)≠0→
       ∃d:LiftVector,(∀j,|d j|≤((Praw-1:ℕ):ℤ)) ∧ x=endSigned
         (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d))
    (hSoft:∀p:ActualFirstSignedChannel432×Link M.val×Fin 3,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 (.inr p)≠0→
       ∃y:LiftVector,(∀j,|y j|≤(Y:ℤ)) ∧ p.2.1.1=rawTopNativePeriodizeLiftSite432 (n:=M.val) y):
    (∑r:ActualFirstNativeUncutRow432 N M,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 r*
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
       (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
       (actualFirstNativeCoarseAffineField432 M Pcoarse b) r)=0:=by
  apply actualFirstNativeLocalStationaryForce432 N M L J hL hNM cutF cutN S κ _ H _
     (fun c f=>(1/(2*(L:ℝ))^2)*b c (orderedFaceAxis f 0) (orderedFaceAxis f 1))
  · intro c x f hx
    obtain ⟨d,hd,rfl⟩:=hFine c x f hx
    have hP:1≤Praw:=by omega
    have hd0(j:Fin 4):|d j|≤(Praw:ℤ):=by
      have h:=hd j
      omega
    have hd1(i j:Fin 4):|d j+firstLiftedAxis432 i j|≤(Praw:ℤ):=by
      have h:=abs_le.mp (hd j)
      rw [abs_le]
      by_cases he:j=i
      · subst j; simp [firstLiftedAxis432]; omega
      · simp [firstLiftedAxis432,Pi.single_eq_of_ne he]; omega
    change curl (actualFirstNativeLocalAffine432 Praw _ (b c) (1/(2*(L:ℝ))^2)) _ _ _=_
    exact actualFirstNativeLocalAffineCurl432 Praw hPraw _ (b c) (hskew c) _ d _ _ hd0 (hd1 _) (hd1 _)
  · intro p hp
    obtain ⟨y,hy,hryt⟩:=hSoft p hp
    rcases p with ⟨h,⟨x,i⟩,col⟩
    dsimp at hryt
    subst x
    exact actualFirstNativeAffineNoiseZero432 N M L J hL hNM cutF cutN S hodd Ppatch Pmid Praw Pcoarse Y
      hPraw hPcoarse hBox hCbox hLocal hPatch hMean b hdiag hskew κ h y hy i col
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAffineStationaryForce432
