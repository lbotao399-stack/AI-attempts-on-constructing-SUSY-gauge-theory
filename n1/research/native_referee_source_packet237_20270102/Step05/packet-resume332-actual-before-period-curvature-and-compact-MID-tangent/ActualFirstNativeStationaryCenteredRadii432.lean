import ActualFirstNativeStationaryAffineRadii432

/-! Same actual first original stationary curvature on explicit local
affine radii. For fixed L/P, κ and ρ, one R is chosen before physical
N,M; all sufficiently large actual uncut periods with those cover
margins have the same quantitative centered read error. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualResolventExponential851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix Topology
open Filter
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def actualFirstNativeStationaryCurvatureError432(L P R:ℕ)(κ ρ:ℝ)(b:Fin 3→Fin 4→Fin 4→ℝ)(r:ℝ):ℝ:=
    let m:=actualFirstNativeGeneratedHtreeLower432 L P κ
    let W0:=actualFirstNativeHtreeWeightBudget432 L P κ ρ
    let U:=W0+2
    let W:=1+W0/U
    let q:=(U-m)/U
    let γ:=splitRate ρ W q
    let C:=U⁻¹*splitConstant ρ W q
    4*(Real.exp (-(γ/2)*((R:ℝ)-r))*(C*actualFirstNativeRawShellConstant432 (γ/2))*
        (actualFirstNativeLtreeWeightCost432 L P κ 0*
         actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P R) (actualFirstNativeAffineCoarseRadius432 L P R) κ b))

theorem actualFirstNativeStationaryCurvatureErrorTendsto432(L P:ℕ)(κ ρ:ℝ)(hρ:0<ρ)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(r:ℝ):
    Tendsto (fun R:ℕ=>actualFirstNativeStationaryCurvatureError432 L P R κ ρ b r) atTop (𝓝 0):=by
  let m:=actualFirstNativeGeneratedHtreeLower432 L P κ
  let W0:=actualFirstNativeHtreeWeightBudget432 L P κ ρ
  let U:=W0+2
  let W:=1+W0/U
  let q:=(U-m)/U
  let γ:=splitRate ρ W q
  let C:=U⁻¹*splitConstant ρ W q
  have hγ:0<γ:=actualFirstNativeGeneratedHtreeRatePositive432 L P κ ρ hρ
  let K:=4*(C*actualFirstNativeRawShellConstant432 (γ/2))*actualFirstNativeLtreeWeightCost432 L P κ 0
  refine (actualFirstNativeAffineRadiiPriceTendsto432 L P κ b (γ/2) (by linarith) K r).congr' (Filter.Eventually.of_forall (fun R=>?_))
  change Real.exp (-(γ/2)*((R:ℝ)-r))*K*actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P R) (actualFirstNativeAffineCoarseRadius432 L P R) κ b =
    4*(Real.exp (-(γ/2)*((R:ℝ)-r))*(C*actualFirstNativeRawShellConstant432 (γ/2))*
      (actualFirstNativeLtreeWeightCost432 L P κ 0*actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P R) (actualFirstNativeAffineCoarseRadius432 L P R) κ b))
  dsimp [K]
  ring

theorem actualFirstNativeStationaryCurvatureErrorBeforePeriod432(L P:ℕ)(κ ρ:ℝ)(hρ:0<ρ)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(r ε:ℝ)(hε:0<ε):
    ∃R0:ℕ,∀R:ℕ,R0≤R→actualFirstNativeStationaryCurvatureError432 L P R κ ρ b r≤ε:=by
  have h:=actualFirstNativeStationaryCurvatureErrorTendsto432 L P κ ρ hρ b r
  have hE:=Metric.tendsto_nhds.mp h ε hε
  obtain ⟨R0,h0⟩:=Filter.eventually_atTop.1 hE
  refine ⟨R0,fun R hR=>?_⟩
  have h:=h0 R hR
  rw [Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans h.le

variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

theorem actualFirstNativeStationaryCenteredRadii432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (hodd:L%2=1)(P R:ℕ)
    (hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPraw:2*actualFirstNativeAffineRawRadius432 L P R<(N*2).val)
    (hPcoarse:2*actualFirstNativeAffineCoarseRadius432 L P R<M.val)
    (hPatch:∀h x j,|(S h).lift x j|≤(P:ℤ))
    (hMean:∀h j,∑x:I,((S h).lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0<ρ)(i j:Fin 4)(c:Fin 3):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let B:=actualFirstNativeCoarseAffineField432 M (actualFirstNativeAffineCoarseRadius432 L P R) b
    let root:=actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)
    let x:=actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B
    |curl (fun e=>actualFirstNativeTreeExtend432 N F x (e,c)) root i j-(1/(2*(L:ℝ))^2)*b c i j|≤
      actualFirstNativeStationaryCurvatureError432 L P R κ ρ b 1:=by
  obtain ⟨hBox,hCbox,hLocal,hFine,hSoft⟩:=actualFirstNativeAffineRadiiGeometry432 L P R
  exact actualFirstNativeStationaryCenteredCurl432 N M L J hL hNM cutF cutN S hardTag midTag hodd P
    (actualFirstNativeAffineMidRadius432 L P R) (actualFirstNativeAffineRawRadius432 L P R)
    (actualFirstNativeAffineCoarseRadius432 L P R) R (actualFirstNativeAffineY432 L P R)
    hPeriod hPraw hPcoarse hBox hCbox hLocal hFine hSoft hPatch hMean b hdiag hskew κ hκ ρ hρ i j c
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeStationaryCurvatureErrorTendsto432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeStationaryCurvatureErrorBeforePeriod432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeStationaryCenteredRadii432
