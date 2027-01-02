import ActualOldNativeRatioLinearFromPhysicalGap432
import ActualOldNativeGramUpperFromWeightedUnified432
import ActualOldNativeRatioComplexCouplingPrice432
/-! Genuine old full selected source j and physical weighted Gram floor.
The complete ratio linear price on any actual used subset is paid by
same own-window exterior residual and actual source magnitude bound.
No independently fitted linear residual. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851 XuGap.ActualPrincipalPathPower851
 XuGap.ActualPhysicalWindowDecay851 XuGap.ActualResolventExponential851
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1LinearBudgetN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1LinearBudgetM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1LinearBudgetMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local instance b1LinearBudgetI:DecidableEq I:=Classical.decEq _
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "d"=>actualOldNativeColumnDist432 N M L
set_option maxHeartbeats 2000000
variable (m ρ B:ℝ)
local notation "M0"=>(B+2)
local notation "γ"=>splitRate ρ (1+B/M0) ((M0-m)/M0)
local notation "K"=>(M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ)
local notation "σ"=>min (ρ/2) (γ/4)
local notation "ε"=>Real.exp (-σ*(r/25))*(B*K)

theorem actualOldNativeCanonicalRatioLinearBudget432 (A:Rows Col R)(hLfit:0<L)(hNM:N.val=L*M.val)(hr:200≤r)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hFloor:((fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hR:∀i,∑k,weightAbs (actualOldNativeColumnDist432 N M L) ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)(hCol:∀k,∑i,weightAbs (actualOldNativeColumnDist432 N M L) ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)
    (Jcap:ℝ)(hJ:0≤Jcap)(hSource:∀q:Col,abs (XuGap.ActualSelectedGramWindowBinding851.fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A q)≤Jcap)
    (S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(Cβ:ℝ)(hCβ:0≤Cβ)(hComplex:‖β‖≤Cβ*y):
    ∀i:S,ratioPrice (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) (actualOldReversePhysicalAllWindows432 (N:=N) L r) (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β (Real.sqrt y)⁻¹ ((⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans (w).loc) (.linear i)≤
      Real.sqrt (Cβ*Real.sqrt y*(B*(ε*K)*Jcap)):=by
  have hm0:m<M0:=by linarith
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le hR hCol
  have h:=actualOldNativeRatioLinearFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hm0 hρ hB hFloor hU hR hCol (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) Jcap hJ hSource
  intro i
  exact (actualOldNativeRatioComplexLinearPrice432 (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) (actualOldReversePhysicalAllWindows432 (N:=N) L r) (fullSelectedSource (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) β y Cβ hy hCβ hComplex ((⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans (w).loc) i).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h ((w).loc i.val)) (mul_nonneg hCβ (Real.sqrt_nonneg _))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioLinearBudget432
