import ActualFirstNativeUncutLocalNormalZero432
import ActualFirstNativeAffineGlobalPointCap432
import ActualFirstNativeLtreeWeightedCap432
import ActualFirstNativeRawActiveShell432

/-! Actual normal residual of the local affine field in generated gauge.
All original rows exactly same E1; bound is fixed physical Ltree column
sum times true global affine row cap; residual zero on actual local
raw periodic ball by its true bounded integer support lift. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeGeneratedAffineResidualCap432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (Ppatch Praw Pcoarse:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(b:Fin 3→Fin 4→Fin 4→ℝ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
    let Ag:=actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag
      (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
    let B:=actualFirstNativeCoarseAffineField432 M Pcoarse b
    ∀j:↥(actualFirstNativeTreeActive432 N F),
      |(Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ Ag B)) j|≤
        actualFirstNativeLtreeWeightCost432 L Ppatch κ 0*actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b:=by
  classical
  intro F Ltree Ag B j
  let E:=actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ Ag B
  have hE:∀r:ActualFirstNativeUncutRow432 N M,|E r|≤actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b:=by
    intro r
    have he:=congrFun (actualFirstNativeGeneratedGaugeE1Read432 N M L J hL hNM cutF cutN S hardTag midTag κ
      (actualFirstNativeRawAffineField432 N cutF cutN L Praw b) B) r
    change E r=actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeRawAffineField432 N cutF cutN L Praw b) B r at he
    rw [he]
    exact actualFirstNativeAffineE1GlobalCap432 N M L J hL hNM cutF cutN S Ppatch Praw Pcoarse hPatch κ b r
  have hCap:∀j:↥(actualFirstNativeTreeActive432 N F),∑r:ActualFirstNativeUncutRow432 N M,|Ltree r j|≤actualFirstNativeLtreeWeightCost432 L Ppatch κ 0:=by
    have h:=actualFirstNativeLtreeWeightedCap432 N M L J hL hNM cutF cutN S F Ppatch hPatch κ 0 le_rfl
    intro j
    simpa only [rawTopNativeRectWeight432,zero_mul,Real.exp_zero,one_mul] using h.2.2 j
  have hB:=actualFirstNativeAffineTensorCapNonneg432 b
  have hE0:0≤actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b:=by
    unfold actualFirstNativeAffineE1Price432 actualFirstNativeAffineRawPrice432 actualFirstNativeAffineCoarsePrice432
    positivity
  change |∑r:ActualFirstNativeUncutRow432 N M,Ltree r j*E r|≤_
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp_rw [abs_mul]
  calc
    _≤∑r:ActualFirstNativeUncutRow432 N M,|Ltree r j| *actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b:=
      Finset.sum_le_sum (fun r _=>mul_le_mul_of_nonneg_left (hE r) (abs_nonneg _))
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hCap j) hE0

theorem actualFirstNativeRawRadiusLift432(x y:Site (N*2).val)(R:ℕ)
    (h:dist (toNativeSite x) (toNativeSite y)≤(R:ℝ)):
    ∃d:LiftVector,(∀i,|d i|≤(R:ℤ))∧y=endSigned x (canonicalRoute d):=by
  classical
  change (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite y):ℝ)≤(R:ℝ) at h
  obtain ⟨d,hd,hb⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec (toNativeSite x) (toNativeSite y)
  refine ⟨d,fun j=>(hb j).trans (by exact_mod_cast h),?_⟩
  symm
  apply (Function.LeftInverse.injective (f:=actualA0OriginalNativeSiteCoord432) actualA0OriginalNativeSiteCoordInv432)
  funext j
  rw [actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net]
  have he(u:Site (N*2).val):toNativeSite u j=actualA0OriginalNativeSiteCoord432 u j:=by
    unfold toNativeSite actualA0OriginalNativeSiteCoord432
    exact (finEquiv_cast _).symm
  rw [←he,←he]
  exact congrFun hd j
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedAffineResidualCap432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawRadiusLift432
