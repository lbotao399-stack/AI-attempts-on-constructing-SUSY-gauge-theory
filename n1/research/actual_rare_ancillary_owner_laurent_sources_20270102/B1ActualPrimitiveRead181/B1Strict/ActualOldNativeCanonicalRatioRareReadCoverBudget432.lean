import ActualOldNativeCanonicalRatioRareHalfCaps432
import ActualOldNativeCanonicalRatioLinearBudget432
import ActualOldNativeRatioPhysicalReadCoverPrice432
/-! Actual physical first registration of the complete original ordered
ratio roster on true coarse-site read cover. Same selected A and actual
Win/O, actual weighted floor, actual j and rare own window gap. No
independent root price, covariance or half-chain fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
 XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851 XuGap.ActualResolventExponential851
 XuGap.ActualRatioHalfWeightChain851
open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1RareCoverBudgetN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RareCoverBudgetM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1RareCoverBudgetMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local instance b1RareCoverBudgetI:DecidableEq I:=Classical.decEq _
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "d"=>actualOldNativeColumnDist432 N M L
set_option maxHeartbeats 3000000
variable (m ρ B:ℝ)
local notation "M0"=>(B+2)
local notation "γ"=>splitRate ρ (1+B/M0) ((M0-m)/M0)
local notation "Kinv"=>(M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ)
local notation "K"=>(Kinv+1)
local notation "σ"=>min (ρ/2) (γ/4)
local notation "η"=>σ/4
local notation "ε"=>Real.exp (-σ*(r/25))*(B*Kinv)
local notation "aa"=>Real.sqrt B*actualOldNativeRatioHalfShell432 L η
local notation "δ"=>Real.sqrt (B*(Kinv*ε))*actualOldNativeRatioHalfShell432 L η

theorem actualOldNativeCanonicalRatioRareReadCoverBudget432(A:Rows Col R)
    (hLfit:0<L)(hNM:N.val=L*M.val)(hr0:200≤r)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (α:ℝ)(hα:0≤α)(hδsmall:δ*Real.exp α≤1/4)
    (hr:Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hFloor:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hR:∀i,∑k,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)
    (hCol:∀k,∑i,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)
    (Jcap:ℝ)(hJ:0≤Jcap)(hSource:∀q:Col,abs (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A q)≤Jcap)
    (S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(Cβ:ℝ)(hCβ:0≤Cβ)(hComplex:‖β‖≤Cβ*y)
    [DecidableEq (RatioLabel Col S)](F:Finset (RatioLabel Col S))(b:ℕ)(root:NativeSite M.val):
    let loc:S↪Col:=(⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans (w).loc
    let π:=ratioPrice (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O
      (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β (Real.sqrt y)⁻¹ loc
    let ℓ:=Real.sqrt (Cβ*Real.sqrt y*(B*(ε*Kinv)*Jcap))
    (∑l∈F.filter (fun l=>root∈actualOldNativeRatioReadSiteSupport432 N M L loc b l),
      π l*Real.exp (α*(actualOldNativeRatioReadCenterSet432 N M L loc l).card))≤
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*(ℓ*Real.exp α+6*δ*Real.sqrt (Cβ/2)*aa*Real.exp (3*α)):=by
  intro loc π ℓ
  obtain ⟨hEr,hEc,hAr,hAc⟩:=actualOldNativeCanonicalRatioRareHalfCaps432 N M L sites r tree A hLfit hNM m ρ B hm hm1 hρ hB hr hFloor hR hCol
  have hMp:0<M0:=by linarith
  have hm0:m<M0:=by linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  have hη:0<η:=by positivity
  have hsh:0≤actualOldNativeRatioHalfShell432 L η:=by
    unfold actualOldNativeRatioHalfShell432
    exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _=>by positivity))
  have hδ:0≤δ:=mul_nonneg (Real.sqrt_nonneg _) hsh
  have ha:0≤aa:=mul_nonneg (Real.sqrt_nonneg _) hsh
  have hLin:=actualOldNativeCanonicalRatioLinearBudget432 N M L sites r tree m ρ B A hLfit hNM hr0 hm hm1 hρ hB hFloor hR hCol Jcap hJ hSource S y hy β Cβ hCβ hComplex
  exact actualOldNativeRatioPhysicalReadCoverPrice432 N M L hLfit hNM (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O
    (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β y Cβ hy hCβ hComplex loc η δ aa α hη.le hδ ha hα hδsmall
    hEr hEc hAr hAc F b root ℓ (Real.sqrt_nonneg _) hLin
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioRareReadCoverBudget432
