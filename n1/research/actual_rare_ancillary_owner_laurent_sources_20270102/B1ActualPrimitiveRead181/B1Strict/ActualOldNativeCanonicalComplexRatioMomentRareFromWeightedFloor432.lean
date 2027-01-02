import ActualOldNativeSelectedUsedComplexRatioMoment432
import ActualOldNativeCanonicalRatioRareGaussianBudget432
/-! Original actual native window moment from genuine full selected
Gram weighted row/column price and floor. The same physical midpoint
O supplies true inverse rows, same covariance, E halfweights, actual
used principal Q and Gaussian. No independently fitted inverse/cov. -/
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
local instance b1MomComplexN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1MomComplexM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1MomComplexMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local instance b1MomComplexI:DecidableEq I:=Classical.decEq _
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
local notation "a"=>Real.sqrt B*actualOldNativeRatioHalfShell432 L η
local notation "ε"=>Real.exp (-σ*(r/25))*(B*Kinv)
local notation "δ"=>Real.sqrt (B*(Kinv*ε))*actualOldNativeRatioHalfShell432 L η

theorem actualOldNativeCanonicalComplexRatioMomentRareFromWeightedFloor432 (A:Rows Col R)
    (hLfit:0<L)(hNM:N.val=L*M.val)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hδsmall:δ≤1/4)
    (hr:Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hrC:Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hFloor:((fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hR:∀i,∑k,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)(hCol:∀k,∑i,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)
    (S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(Cβ:ℝ)(hCβ:0≤Cβ)(hComplex:‖β‖≤Cβ*y)
    [DecidableEq (RatioLabel Col S)] (F:Finset (RatioLabel Col S))(p:ℕ)(ℓ:ℝ)
    (hLin:∀i:S,ratioPrice (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β (Real.sqrt y)⁻¹ ((⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans (w).loc) (.linear i)≤ℓ)
    (hSmall:ℓ+6*δ*Real.sqrt (Cβ/2)*a≤1)
    (hHit:4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (Cβ/2)*a)*((y/β.re)*K)≤1):
    let D:=((w).cov A).submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    let s:=y/β.re
    let loc:S↪Col:=(⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans (w).loc
    let b:=ratioPrice (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β (Real.sqrt y)⁻¹ loc
    let Q:=y⁻¹•D⁻¹
    (∫⁻z,ENNReal.ofReal (‖∏l∈F,(Complex.exp (ratioExponent (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β (Real.sqrt y)⁻¹ loc z l)-1)‖^p*
      ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖))≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card S:ℝ)/2))*
      ENNReal.ofReal (((∏l∈F,2*b l)^p)*Real.exp ((p:ℝ)*(1+4*s*K)*(∑l∈F,b l))):=by
  obtain ⟨hC,hγ,hη,hK,ha,hOwn,hEr,hEc,hAr,hAc⟩:=actualOldNativeCanonicalRatioRareGaussianBudget432 N M L sites r tree m ρ B A hLfit hNM hm hm1 hρ hB hr hrC y hy hFloor hR hCol
  have hsh:0≤actualOldNativeRatioHalfShell432 L η:=by
    unfold actualOldNativeRatioHalfShell432
    exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _=>by positivity))
  have hδ:0≤δ:=mul_nonneg (Real.sqrt_nonneg _) hsh
  exact actualOldNativeSelectedUsedComplexRatioMoment432 w A O (by intro i;rfl) hC d (γ/2) K (by positivity) hK
    (fun _ _=>dist_nonneg) (fun _ _=>dist_comm _ _) hOwn S y hy β hβ Cβ hCβ hComplex η δ a hη.le hδ hδsmall ha
    hEr hEc hAr hAc F p ℓ hLin hSmall hHit
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalComplexRatioMomentRareFromWeightedFloor432
