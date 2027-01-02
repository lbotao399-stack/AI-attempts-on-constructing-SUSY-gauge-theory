import ActualFirstNativeStationaryRawCurlCompare432

/-! Literal lifted local first raw face of actual generated finite stationary linear field. Actual gauge subtraction preserves curl, physical one-step reads are within unit distance, local affine exact curl coefficient has scale (2L)^-2. -/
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

theorem actualFirstNativeStationaryLocalCurl432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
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
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0<ρ)(d:LiftVector)(hd:∀k,|d k|+1≤(Praw:ℤ))(i j:Fin 4)(c:Fin 3):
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
    let p:=endSigned root (canonicalRoute d)
    let r:ℝ:=(canonicalRoute d).length+1
    let x:=actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B
    |curl (fun e=>actualFirstNativeTreeExtend432 N F x (e,c)) p i j-(1/(2*(L:ℝ))^2)*b c i j|≤
    4*(Real.exp (-(γ/2)*((R:ℝ)-r))*(C*actualFirstNativeRawShellConstant432 (γ/2))*
        (actualFirstNativeLtreeWeightCost432 L Ppatch κ 0*actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b)):=by
  classical
  intro F A B m W0 U W q γ C root p r x
  let E:=Real.exp (-(γ/2)*((R:ℝ)-r))*(C*actualFirstNativeRawShellConstant432 (γ/2))*
        (actualFirstNativeLtreeWeightCost432 L Ppatch κ 0*actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b)
  have hCor:=actualFirstNativeGeneratedAffineCompare432 N M L J hL hNM cutF cutN S hardTag midTag
    hodd Ppatch Pmid Praw Pcoarse R Y hPeriod hPraw hPcoarse hBox hCbox hLocal hFine hSoft hPatch hMean b hdiag hskew κ hκ ρ hρ r
  change ∀k:↥(actualFirstNativeTreeActive432 N F),dist (toNativeSite root) (toNativeSite k.val.1.1)≤r→|x k-A k.val|≤E at hCor
  have hAct:=actualFirstNativeGeneratedActiveRepresentation432 N M L hL hNM cutF cutN hardTag midTag
     (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
  change actualFirstNativeTreeExtend432 N F (fun k=>A k.val)=A at hAct
  have hBase:dist (toNativeSite root) (toNativeSite p)≤((canonicalRoute d).length:ℝ):=actualFirstNativePathMetric432 root (canonicalRoute d)
  have hStep(k:Fin 4):dist (toNativeSite p) (toNativeSite (advance p k))≤1:=by simpa [endSigned,stepEnd] using actualFirstNativePathMetric432 p [.inl k]
  have hRead(q:Link (N*2).val×Fin 3)(hq:q=((p,i),c)∨q=((advance p i,j),c)∨q=((advance p j,i),c)∨q=((p,j),c)):
      ∀h:q∈actualFirstNativeTreeActive432 N F,|x ⟨q,h⟩-A q|≤E:=by
    intro h
    apply hCor ⟨q,h⟩
    change dist (toNativeSite root) (toNativeSite q.1.1)≤r
    rcases hq with hq|hq|hq|hq
    · rw [hq];exact hBase.trans (by dsimp [r];linarith)
    · rw [hq]
      exact (dist_triangle (toNativeSite root) (toNativeSite p) (toNativeSite (advance p i))).trans (by exact add_le_add hBase (hStep i))
    · rw [hq]
      exact (dist_triangle (toNativeSite root) (toNativeSite p) (toNativeSite (advance p j))).trans (by exact add_le_add hBase (hStep j))
    · rw [hq];exact hBase.trans (by dsimp [r];linarith)
  have hE:0≤E:=by
    unfold E
    have hInv:=actualFirstNativeGeneratedHtreeInverseExp432 N M L J hL hNM cutF cutN S hardTag midTag Ppatch hPeriod hPatch κ hκ ρ hρ
    change 0<γ∧0≤C∧_ at hInv
    have hShell:0≤actualFirstNativeRawShellConstant432 (γ/2):=by unfold actualFirstNativeRawShellConstant432;positivity
    have hB:=actualFirstNativeAffineTensorCapNonneg432 b
    have hLtree:0≤actualFirstNativeLtreeWeightCost432 L Ppatch κ 0:=by unfold actualFirstNativeLtreeWeightCost432 actualFirstNativeLtreePointCap432;positivity
    have hAff:0≤actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b:=by
      unfold actualFirstNativeAffineE1Price432 actualFirstNativeAffineRawPrice432 actualFirstNativeAffineCoarsePrice432
      positivity
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hInv.2.1 hShell)) (mul_nonneg hLtree hAff)
  have h:=actualFirstNativeGeneratedActiveCurlPrice432 N F x (fun k=>A k.val) p i j c E hE hRead
  rw [hAct] at h
  have hGauge:curl (fun e=>A (e,c)) p i j=
      curl (actualFirstNativeLocalAffine432 Praw root (b c) (1/(2*(L:ℝ))^2)) p i j:=by
    exact actualFirstNativeTreeLinearGaugeCurl432 F
      (actualFirstNativeLocalAffine432 Praw root (b c) (1/(2*(L:ℝ))^2)) p i j
  have hd0:∀k,|d k|≤(Praw:ℤ):=fun k=>by linarith [hd k]
  have hdu(k v:Fin 4):|d k+firstLiftedAxis432 v k|≤(Praw:ℤ):=by
    refine (abs_add_le _ _).trans ?_
    have hv:|firstLiftedAxis432 v k|≤(1:ℤ):=by
      by_cases h:k=v
      · subst k;simp [firstLiftedAxis432]
      · simp [firstLiftedAxis432,Pi.single_eq_of_ne h]
    linarith [hd k]
  have hA:=actualFirstNativeLocalAffineCurl432 Praw hPraw root (b c) (hskew c) (1/(2*(L:ℝ))^2)
    d i j hd0 (fun k=>hdu k i) (fun k=>hdu k j)
  change curl (actualFirstNativeLocalAffine432 Praw root (b c) (1/(2*(L:ℝ))^2)) p i j=_ at hA
  rw [hGauge,hA] at h
  exact h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeStationaryLocalCurl432
