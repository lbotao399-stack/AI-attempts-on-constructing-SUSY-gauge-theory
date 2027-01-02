import ActualFirstNativeGeneratedStationaryCorrection432
import ActualFirstNativeLocalAffineResidualPrice432
import ActualFirstNativeGeneratedHtreeInverse432

/-! Actual local constant-curvature stationary comparison for original
finite generated first active matrix. The exact residual of true local
affine gauge field vanishes in actual raw metric ball R; globally it
has the same actual Ltree/E1 uniform polynomial cap. Actual Htree
weighted inverse pays the remote residual with exp(-γ/2(R-r)).
No global affine field nor independent stationary/source fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualResolventExponential851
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

theorem actualFirstNativeGeneratedAffineCompare432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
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
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0<ρ)(r:ℝ):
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
    ∀i:↥(actualFirstNativeTreeActive432 N F),
      dist (toNativeSite (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0))) (toNativeSite i.val.1.1)≤r→
      |actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B i-A i.val|≤
      Real.exp (-(γ/2)*((R:ℝ)-r))*(C*actualFirstNativeRawShellConstant432 (γ/2))*
        (actualFirstNativeLtreeWeightCost432 L Ppatch κ 0*actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b):=by
  classical
  intro F A B m W0 U W q γ C i hi
  let H:=actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F
  let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  let root:=actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)
  let a:=fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1
  let res:=Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B)
  let C0:=actualFirstNativeLtreeWeightCost432 L Ppatch κ 0*actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b
  let Cinv:=C*actualFirstNativeRawShellConstant432 (γ/2)
  have hAct:=actualFirstNativeGeneratedActiveRepresentation432 N M L hL hNM cutF cutN hardTag midTag
     (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
  change actualFirstNativeTreeExtend432 N F (fun j=>A j.val)=A at hAct
  have hCor:=congrFun (actualFirstNativeGeneratedStationaryCorrection432 N M L J hL hNM cutF cutN S hardTag midTag Ppatch hPeriod hPatch κ hκ B (fun j=>A j.val)) i
  change actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B i-A i.val =
    (-(H⁻¹)*ᵥ(Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F (fun j=>A j.val)) B))) i at hCor
  rw [hAct] at hCor
  change _= (-(H⁻¹)*ᵥres) i at hCor
  have hRes:∀j,|res j|≤C0:=actualFirstNativeGeneratedAffineResidualCap432 N M L J hL hNM cutF cutN S hardTag midTag Ppatch Praw Pcoarse hPatch κ b
  have hZero(j:↥(actualFirstNativeTreeActive432 N F))(hj:dist (toNativeSite root) (a j)≤(R:ℝ)):res j=0:=by
    have hlocal:=actualFirstNativeRawRadiusLift432 N root j.val.1.1 R hj
    have hn:=actualFirstNativeLocalGeneratedNormalZero432 N M L J hL hNM cutF cutN S hardTag midTag hodd Ppatch Pmid Praw Pcoarse R Y
       hPraw hPcoarse hBox hCbox hLocal hFine hSoft hPatch hMean b hdiag hskew κ j hlocal
    have he:=congrFun (actualFirstNativeActiveNormalResidual432 N M L J hL hNM cutF cutN S κ F (fun j=>A j.val) B) j
    change (Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F (fun j=>A j.val)) B)) j=_ at he
    rw [hAct] at he
    exact he.trans hn
  obtain ⟨hγ,hInv⟩:=actualFirstNativeGeneratedHtreeInverseWeighted432 N M L J hL hNM cutF cutN S hardTag midTag Ppatch hPeriod hPatch κ hκ ρ hρ
  change rawTopNativeRectCap432 a a (γ/2) H⁻¹ Cinv at hInv
  have hC0:0≤C0:=by
    unfold C0 actualFirstNativeLtreeWeightCost432 actualFirstNativeLtreePointCap432 actualFirstNativeAffineE1Price432 actualFirstNativeAffineRawPrice432 actualFirstNativeAffineCoarsePrice432
    have hB:=actualFirstNativeAffineTensorCapNonneg432 b
    positivity
  have hterm(j:↥(actualFirstNativeTreeActive432 N F)):
      |H⁻¹ i j*res j|≤Real.exp (-(γ/2)*((R:ℝ)-r))*rawTopNativeRectWeight432 a a (γ/2) H⁻¹ i j*C0:=by
    by_cases hz:dist (toNativeSite root) (a j)≤(R:ℝ)
    · rw [hZero j hz,mul_zero,abs_zero]
      unfold rawTopNativeRectWeight432
      positivity
    · have hd:((R:ℝ)-r)≤dist (a i) (a j):=by
        have htri:=dist_triangle (toNativeSite root) (a i) (a j)
        change dist (toNativeSite root) (a i)≤r at hi
        linarith [lt_of_not_ge hz]
      have he:1≤Real.exp ((γ/2)*(dist (a i) (a j)-((R:ℝ)-r))):=Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr hd))
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hRes j) (abs_nonneg _)).trans ?_
      unfold rawTopNativeRectWeight432
      have h' := mul_le_mul_of_nonneg_right he (mul_nonneg (abs_nonneg (H⁻¹ i j)) hC0)
      rw [show (γ/2)*(dist (a i) (a j)-((R:ℝ)-r))=-(γ/2)*((R:ℝ)-r)+(γ/2)*dist (a i) (a j) by ring,Real.exp_add,one_mul] at h'
      convert h' using 1 <;> ring
  rw [hCor,Matrix.neg_mulVec]
  change |-(∑j,H⁻¹ i j*res j)|≤_
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _≤∑j,Real.exp (-(γ/2)*((R:ℝ)-r))*rawTopNativeRectWeight432 a a (γ/2) H⁻¹ i j*C0:=Finset.sum_le_sum (fun j _=>hterm j)
    _=Real.exp (-(γ/2)*((R:ℝ)-r))*(∑j,rawTopNativeRectWeight432 a a (γ/2) H⁻¹ i j)*C0:=by simp only [←Finset.sum_mul,←Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hInv.2.1 i) (Real.exp_nonneg _)) hC0
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedAffineCompare432
