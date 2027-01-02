import ActualFirstNativeStationaryLocalCurl432

/-! Literal centered first raw face of actual generated finite stationary linear field. Actual gauge subtraction preserves curl, physical one-step reads are within unit distance, local affine exact curl coefficient has scale (2L)^-2. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualResolventExponential851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

theorem actualFirstNativeStationaryCenteredCurl432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (hodd:L%2=1)(Ppatch Pmid Praw Pcoarse R Y:ℕ)
    (hPeriod:2*actualFirstNativeFloorRadius432 L Ppatch (24*L+5)<(N*2).val)
    (hPraw:2*Praw<(N*2).val)(hPcoarse:2*Pcoarse<M.val)
    (hBox:2*Pmid+3≤Praw)(hCbox:Y+1≤Pcoarse)(hLocal:L*Y+L+9*Ppatch≤Pmid)
    (hFine:R+2≤Praw)(hSoft:4*R+2*(4*Ppatch+8*Ppatch+2*L)+1≤Y)
    (hPatch:∀h x j,|(S h).lift x j|≤(Ppatch:ℤ))
    (hMean:∀h j,∑x:I,((S h).lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0<ρ)(i j:Fin 4)(c:Fin 3):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let A:=actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag
      (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
    let B:=actualFirstNativeCoarseAffineField432 M Pcoarse b
    let m:=actualFirstNativeGeneratedHtreeLower432 L Ppatch κ
    let W0:=actualFirstNativeHtreeWeightBudget432 L Ppatch κ ρ
    let U:=W0+2
    let W:=1+W0/U
    let q:=(U-m)/U
    let γ:=splitRate ρ W q
    let C:=U⁻¹*splitConstant ρ W q
    let root:=actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)
    let x:=actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B
    |curl (fun e=>actualFirstNativeTreeExtend432 N F x (e,c)) root i j-(1/(2*(L:ℝ))^2)*b c i j|≤
    4*(Real.exp (-(γ/2)*((R:ℝ)-1))*(C*actualFirstNativeRawShellConstant432 (γ/2))*
        (actualFirstNativeLtreeWeightCost432 L Ppatch κ 0*actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b)):=by
  have h:=actualFirstNativeStationaryLocalCurl432 N M L J hL hNM cutF cutN S hardTag midTag
     hodd Ppatch Pmid Praw Pcoarse R Y hPeriod hPraw hPcoarse hBox hCbox hLocal hFine hSoft hPatch hMean b hdiag hskew κ hκ ρ hρ 0
       (by intro k;simp;omega) i j c
  have hz:canonicalRoute (0:LiftVector)=[]:=List.eq_nil_of_length_eq_zero (by rw [canonicalRoute_length];simp)
  simpa only [hz,List.length_nil,Nat.cast_zero,zero_add,endSigned] using h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeStationaryCenteredCurl432
