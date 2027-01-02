import ActualOldNativeDetActualSelectedAllDepthCover432
import ActualOldNativeDetRareCommonStageRadius432
import ActualOldNativeGramUpperFromWeightedUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
  XuGap.ActualResolventExponential851
open MeasureTheory Set
open XuGap.ActualNativeInverseShell851
open scoped BigOperators Matrix Matrix.Norms.Operator
variable (N M:ℕ+)(L:ℕ)
local instance b1RareSelectedb1DetDepthPhysicalN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RareSelectedb1DetDepthPhysicalM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1RareSelectedb1DetDepthPhysicalMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance b1RareSelectedb1DetDepthPhysicalAct (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetActualSelectedRareAllDepthCover432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (tree:Link N.val→Bool)(A:Rows Col R)(m ρ B:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)


    (Aflat:Rows Col R)
    (hLf:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haRf:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat) i j≤B)
    (haCf:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat) i j≤B)
    (α Cb:ℝ)(hα:0≤α)(hCb:0≤Cb)
    (hRadius:actualOldNativeDetRareCommonStageRadius432 L m ρ B α Cb hm hm1 hρ hB hα hCb≤r)
    (b:ℕ)(hb:(b:ℝ)≤Cb*(1+r))(root:NativeSite M.val):
    let M0:=B+2
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let K:=M0⁻¹*KR
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    let Sh:=Real.exp ((σ/4)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((σ/4)/(L:ℝ))
    let W0:=Real.sqrt (KR*KE/M0)*Sh
    let δW:=Real.sqrt (KE/M0)*Sh
    let C0:=Real.sqrt (B*(K*ε))
    let δC:=C0*Sh
    let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
    let F:=fun l:ActualFirstPhysicalDeterminantLabel432 (Link N.val)=>
      if root∈actualOldNativeDetReadSiteSupport432 N M L b l then
        Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O l| *
        Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l).card) else 0
    Summable (fun l:ActualOldNativeDetOriginalTailLabel432 (Link N.val)=>F l.val)∧
    (∑'l:ActualOldNativeDetOriginalTailLabel432 (Link N.val),F l.val)≤Real.exp (-σ*r/100):=by
  classical
  intro M0 G Gflat O γ KR K σ ε KE Sh W0 δW C0 δC J0 F
  have hM:m<M0:=by dsimp [M0];linarith
  have hStage:=actualOldNativeDetRareCommonStageRadiusPrice432 L m ρ B α Cb hm hm1 hρ hB hα hCb r hRadius b hb
  let sites0:Empty→Finset (NativeSite M.val):=Empty.elim
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le haR haC
  have hUf:=actualOldNativeGramUpperFromWeighted432 N M L sites0 r tree Aflat ρ B hρ.le haRf haCf
  have hAll:=actualOldNativeDetActualSelectedAllDepthCover432 N M L hLfit hNM sites r hStage.1 tree A m M0 ρ B hm hM hρ hB hL hU haR haC
    Aflat hLf hUf haRf haCf (by simpa only [mul_assoc] using hStage.2.1) α hα b root hStage.2.2.1 hStage.2.2.2.1
  exact ⟨hAll.1,hAll.2.trans hStage.2.2.2.2⟩
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetActualSelectedRareAllDepthCover432
