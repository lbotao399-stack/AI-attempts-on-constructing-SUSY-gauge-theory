import XuGap.ActualCommonRNU18Registry
import XuGap.NativeOriginalE4ActualSourcePacket948
import XuGap.ActualTaggedCommonNormalizedChart
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4000000
set_option hygiene false
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
  {S:JointSpectrum H} (G:ActualRNU18Registry S W L)
local notation "Z₀"=>G.sector
-- All subsequent source labels are the actual same original U1 field register.
variable (K:ActualOperators8Labels (Z₀).fields) (A:ActualFreeFZAnchors (Z₀).fields)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=((Z₀).fields.smear (p,w) f.val).act)
  (hTag:∀ i,(Z₀).fields.parity i=i.1)
  (π:Bool→Module.End ℂ W)
  (hSum:∀ w,π false w+π true w=w)
  (hProj:∀ f p t w,R f t (π p w)=if p=t then R f t w else 0)
  (detect:∀ w:W,(∀ f t,R f t w=0)→w=0)
  (q bar:Fin 2→Module.End ℂ W)
  (hq:∀ i p w,K.qLabel i (p,w)=(!p,q i w))
  (hb:∀ i p w,K.barLabel i (p,w)=(!p,bar i w))
  (J:Fin 2→Fin 2→W)
  (hJ:∀ i j,A.J i j=Finsupp.single (false,J i j) 1)
  (hJE:∀ i j,π false (J i j)=J i j)
  (U:SpinStress W)
  (M:W→ₛₗ[starRingEnd ℂ]W)
  (hConj:∀ p w,(Z₀).fields.conjugate (p,w)=(p,M w))
local notation "L₀"=>ActualFreeLabelClosure.fromTagged (Z₀).fields hTag R read
local notation "e"=>actualTaggedCommonEquiv Z₀ K A R read hTag π hSum hProj detect
local notation "hRead"=>actualTaggedCommonEquiv_smear Z₀ K A R read hTag π hSum hProj detect
local notation "F"=>actualFaithfulPointMultiplet (Z₀).fields K A
local notation "C"=>actualFaithfulChart Z₀ K A L₀
variable (hBlock:ActualCommonFullStressBlocks (fun i=>descentPhase • q i) (fun i=>descentPhase • bar i) (actualCommonClassDeriv q bar) J U (κ:=2))
    (hWard:ActualOriginalStressWard (Z:=Z₀) (fun j=>(false,upperStress U j 0)))
    (iχ:Bool×W)
local notation "v"=>G.scalar iχ
variable {Bspin:SpinKinematics (Z₀).action} {Rlor:PointLorentz C Bspin}
  (Ppar:PointParity Rlor) (cap:CapLift (Z₀).action) (circle:PhysicalCircles C v)
  (hr:∀ z:WeylPair,OriginalE4OddShellBound851 C ((F).rightHook.currentCurl z))
  (hl:∀ z:WeylPair,OriginalE4OddShellBound851 C ((F).leftHook.currentCurl z))
  (hv:v≠0)
  (hChiral:∀ f:OriginalRealCompactTest,((Z₀).fields.smear iχ f.val).act=(A.fz f).scalar)

include read hTag hSum hProj detect hq hb hJ hJE hConj hBlock hWard Ppar cap circle hr hl hv hChiral in
/-- Actual U1 selected application of the PUBLISHED E4 terminal theorem.
The selected sector is constructed from the literal U1 finite field register,
its own Ω and actual spectral momentum; the chart, normalization κ=2,
label, dagger and compact Ward law come from the original tagged source.
The only scalar here is the literal selected chiral point read. -/
theorem actualRNU18Terminal :
    (∀ f:OriginalRealCompactTest,((Z₀).fields.smear iχ f.val).act=(A.fz f).scalar) ∧
      ∃ d:ℝ,0<d∧S.HP d=0∧LinearMap.range (S.cut d).toLinearMap=Submodule.span ℂ ({(G.Ω:H)}:Set H)∧
      ∀ p∈jointSupport S.μ,p=0∨d^2≤p.1^2-‖p.2‖^2:=by
  let packet:=nativeE4ActualSourcePacket Z₀ K A L₀ e hRead M hConj hTag
  have norm:=actualTaggedCommonNormalizedChart Z₀ K A R read hTag π hSum hProj detect q bar hq hb J hJ hJE U M hConj hBlock hWard
  exact ⟨hChiral,NativeE4SourcePacket.terminal C (nativeE1TensorLabel Z₀ K A e) Ppar packet norm cap hv circle hr hl⟩


variable {I Dsrc:Type*} [Fintype I]
include read hTag hSum hProj detect hq hb hJ hJE hConj hBlock hWard Ppar cap circle hr hl hChiral in
/-- Same terminal from the literal original compensated selected scalar
source; no independently assumed nonzero v. The two-point square must
be identified with the SAME registry point read by original Eq12. -/
theorem actualRNU18TerminalFromSource (l:Filter Dsrc) [NeBot l]
    (Zpart u:Dsrc→ℝ) (N:I→Dsrc→ℝ) (Cpart b dP:ℝ) (hC:0<Cpart) (hpos:0<b) (hd:0<dP)
    (hbound:∀ᶠ j in l,0<Real.exp (-(u j))*Zpart j∧Real.exp (-(u j))*Zpart j≤Cpart∧b≤∑ i,Real.exp (-(u j))*N i j)
    (fMass gMass:I→ℝ) (hf:∀ i,0≤fMass i) (hg:∀ i,0≤gMass i)
    (ξP ξA:ℝ) (hSame:ξP=ξA)
    (hlim:∀ i,Tendsto (fun j=>N i j/Zpart j) l (𝓝 (ξP*(dP^8*fMass i*gMass i))))
    (hEq:(G.scalar iχ)^2=(ξA:ℂ)):
    (∀ f:OriginalRealCompactTest,((Z₀).fields.smear iχ f.val).act=(A.fz f).scalar) ∧
      ∃ d:ℝ,0<d∧S.HP d=0∧LinearMap.range (S.cut d).toLinearMap=Submodule.span ℂ ({(G.Ω:H)}:Set H)∧
      ∀ p∈jointSupport S.μ,p=0∨d^2≤p.1^2-‖p.2‖^2:=by
  have hv₀:=G.nonzero iχ l Zpart u N Cpart b dP hC hpos hd hbound fMass gMass hf hg ξP ξA hSame hlim hEq
  exact actualRNU18Terminal G K A R read hTag π hSum hProj detect q bar hq hb J hJ hJE U M hConj hBlock hWard iχ Ppar cap circle hr hl hv₀ hChiral

#print axioms XuGap.NativeSchwartz.actualRNU18TerminalFromSource

#print axioms XuGap.NativeSchwartz.actualRNU18Terminal
end XuGap.NativeSchwartz
