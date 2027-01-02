import ActualOldNativeCanonicalComplexRatioMomentRareFromWeightedFloor432
import ActualOldNativeDetFiniteMayerHalfPrice432
import ActualOldNativeDetActualSelectedRareAllDepthCover432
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
local instance b1MixedDetRatioN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1MixedDetRatioM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1MixedDetRatioMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local instance b1MixedDetRatioI:DecidableEq I:=Classical.decEq _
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

theorem actualOldNativeCanonicalMixedDetRatioMoment432 (A:Rows Col R)
    (hLfit:0<L)(hNM:N.val=L*M.val)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hδsmall:δ≤1/4)
    (hr:Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hrC:Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hFloor:((fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hR:∀i,∑k,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)(hCol:∀k,∑i,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)
    (AflatRows:Rows Col R)
    (hFloorf:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) AflatRows-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hRowf:∀i,∑j,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) AflatRows) i j≤B)
    (hColf:∀j,∑i,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) AflatRows) i j≤B)
    (α Cb:ℝ)(hα:0≤α)(hCb:0≤Cb)
    (hRareDet:actualOldNativeDetRareCommonStageRadius432 L m ρ B α Cb hm hm1 hρ hB hα hCb≤r)
    (bdet:ℕ)(hbd:(bdet:ℝ)≤Cb*(1+r))
    (Fd:Finset (ActualOldNativeDetOriginalTailLabel432 (Link N.val)))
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
    let G:=fullSelectedGram w A
    let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) AflatRows
    let t:=∏l∈Fd,(Complex.exp (-(actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O l.val:ℂ))-1)
    let Hd:=∏l∈Fd,2*Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O l.val|
    (∫⁻z,ENNReal.ofReal (‖t*(∏l∈F,(Complex.exp (ratioExponent (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β (Real.sqrt y)⁻¹ loc z l)-1))‖^p*
      ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖))≤
      ENNReal.ofReal (Hd^p)*(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card S:ℝ)/2))*
      ENNReal.ofReal (((∏l∈F,2*b l)^p)*Real.exp ((p:ℝ)*(1+4*s*K)*(∑l∈F,b l)))):=by
  classical
  intro D s loc b Q G Gflat t Hd
  have hStage:=actualOldNativeDetRareCommonStageRadiusPrice432 L m ρ B α Cb hm hm1 hρ hB hα hCb r hRareDet bdet hbd
  have hr0:0≤r:=by linarith [hStage.1]
  have hMp:0<M0:=by linarith
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hC1:Real.exp (-σ*r/100)≤1:=Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hσ.le hr0])
  have hDet:‖t‖≤Hd:=actualOldNativeDetFiniteMayerHalfPrice432 N M L G Gflat O O α (Real.exp (-σ*r/100)) hα (Real.exp_nonneg _) hC1 bdet
    (fun root=>actualOldNativeDetActualSelectedRareAllDepthCover432 N M L hLfit hNM sites r tree A m ρ B hm hm1 hρ hB hFloor hR hCol AflatRows hFloorf hRowf hColf α Cb hα hCb hRareDet bdet hbd root) Fd
  have hRatio:=actualOldNativeCanonicalComplexRatioMomentRareFromWeightedFloor432 N M L sites r tree m ρ B A hLfit hNM hm hm1 hρ hB hδsmall hr hrC hFloor hR hCol S y hy β hβ Cβ hCβ hComplex F p ℓ hLin hSmall hHit
  have hEq: (∫⁻z,ENNReal.ofReal (‖t*(∏l∈F,(Complex.exp (ratioExponent G O (fullSelectedSource w A) β (Real.sqrt y)⁻¹ loc z l)-1))‖^p*
      ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖)) =
    ENNReal.ofReal (‖t‖^p)*(∫⁻z,ENNReal.ofReal (‖∏l∈F,(Complex.exp (ratioExponent G O (fullSelectedSource w A) β (Real.sqrt y)⁻¹ loc z l)-1)‖^p*
      ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖)):=by
    simp_rw [norm_mul,mul_pow,mul_assoc,ENNReal.ofReal_mul (by positivity : 0≤‖t‖^p)]
    rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [hEq]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hDet _)) hRatio
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalMixedDetRatioMoment432
