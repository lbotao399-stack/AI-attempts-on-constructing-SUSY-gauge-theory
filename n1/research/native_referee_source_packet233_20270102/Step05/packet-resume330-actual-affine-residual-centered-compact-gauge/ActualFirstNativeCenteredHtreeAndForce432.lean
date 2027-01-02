import ActualFirstNativeSharedCenteredPatch432

/-! Same explicit complete centered protected rectangle lifts, root and
J-fold member registration populate actual generated Htree floor and
local affine physical force. Order and frame are those of a registered
input; no second protected minimizing choice is introduced. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeCenteredSharedFamily432
    (order:ActualFirstSignedChannel432→Site M.val→FrameOrder)
    (z:ActualFirstSignedChannel432→Site M.val→FrameVec (ActualFirstNativeCenteredPatch432 L J)):
    ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=ActualFirstNativeCenteredPatch432 L J):=
    fun h=>actualFirstNativeSharedCenteredPatch432 L J N M hNM (order h) (z h)

theorem actualFirstNativeCenteredGeneratedHtreeFloor432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (order:ActualFirstSignedChannel432→Site M.val→FrameOrder)
    (z:ActualFirstSignedChannel432→Site M.val→FrameVec (ActualFirstNativeCenteredPatch432 L J))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (hPeriod:2*actualFirstNativeFloorRadius432 L ((J+3)*L) (24*L+5)<(N*2).val)
    (κ:ℝ)(hκ:0<κ):
    let S:=actualFirstNativeCenteredSharedFamily432 N M L J hNM order z
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    ∀x:↥(actualFirstNativeTreeActive432 N F)→ℝ,
      ∑j,x j^2≤actualFirstNativeHtreeFloorConstant432 L ((J+3)*L) (24*L+5) κ*
       (x⬝ᵥ(actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F*ᵥx)):=by
  dsimp only
  apply actualFirstGeneratedNativeHtreeFloor432 N M L J hL hNM cutF cutN _ hardTag midTag ((J+3)*L) hPeriod _ κ hκ
  intro h x i
  exact actualFirstNativeCenteredPatchBound432 L J x i

theorem actualFirstNativeCenteredGeneratedAffineForce432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (order:ActualFirstSignedChannel432→Site M.val→FrameOrder)
    (z:ActualFirstSignedChannel432→Site M.val→FrameVec (ActualFirstNativeCenteredPatch432 L J))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (hodd:L%2=1)(Pmid Praw Pcoarse R Y:ℕ)
    (hPraw:2*Praw<(N*2).val)(hPcoarse:2*Pcoarse<M.val)
    (hBox:2*Pmid+3≤Praw)(hCbox:Y+1≤Pcoarse)(hLocal:L*Y+L+9*((J+3)*L)≤Pmid)
    (hFine:R+2≤Praw)(hSoft:4*R+2*(4*((J+3)*L)+8*((J+3)*L)+2*L)+1≤Y)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ)(H:ActualFirstNativePotential432 (N*2).val)
    (hStrike:∀q:Link (N*2).val,∀c:Fin 3,H (q,c)≠0→∃d:LiftVector,(∀j,|d j|≤(R:ℤ)) ∧
      q.1=endSigned (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d)):
    let S:=actualFirstNativeCenteredSharedFamily432 N M L J hNM order z
    (∑r:ActualFirstNativeUncutRow432 N M,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 r*
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
       (actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag
         (actualFirstNativeRawAffineField432 N cutF cutN L Praw b))
       (actualFirstNativeCoarseAffineField432 M Pcoarse b) r)=0:=by
  dsimp only
  apply actualFirstNativeGeneratedAffineForce432 N M L J hL hNM cutF cutN _ hardTag midTag hodd ((J+3)*L) Pmid Praw Pcoarse R Y
    hPraw hPcoarse hBox hCbox hLocal hFine hSoft _ _ b hdiag hskew κ H hStrike
  · intro h x i
    exact actualFirstNativeCenteredPatchBound432 L J x i
  · intro h j
    exact (actualFirstNativeSharedCenteredPatchGeometry432 L J N M hNM (order h) (z h)).2 j
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeCenteredGeneratedHtreeFloor432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeCenteredGeneratedAffineForce432
