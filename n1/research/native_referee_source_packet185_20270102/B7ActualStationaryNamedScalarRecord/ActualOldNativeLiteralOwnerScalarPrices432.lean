
import ActualOldNativeLiteralStationaryOwnerNumericalAt432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable (step:ActualOrdinaryHistoryStep)(J0:ℕ)(κmin D0:ℝ)(v:ActualPhysicalRowScalars)(r:ℝ)(cut:ℕ)(s:ℝ)
variable (δF δQ Cn δc δ Wth cchart cfrozen Cd:ℝ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J0 step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J0 step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J0 step.J κmin D0
local notation "Kc"=>actualOldNativeScheduledNCap432 J0 step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J0 κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)
local notation "Ggeo"=>actualOldNativeLiftGeom432 η
local notation "Hgeo"=>actualOldNativeLiftGeom432 (η/2)
local notation "Ecap"=>3*(Fintype.card HistTwo:ℝ)*Ke*Ggeo
local notation "ECcap"=>3*(Fintype.card HistTwo:ℝ)*Kec*Ggeo
local notation "Wcap"=>3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo
local notation "Ccap"=>Real.sqrt (row).cdout+Wcap
local notation "Dcap"=>1+Ggeo^2*(1296*Kf^2+432*Kn^2+1728*Kc^2)

local notation "kk"=>fun K:ℕ=>4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹

local notation "Rbox"=>fun K:ℕ=>K+2
local notation "LfR"=>fun K:ℕ=>kk K*(6*(step.L:ℝ)^4*(2*((K+2:ℕ):ℝ)+1)^4)
local notation "LfC"=>fun K:ℕ=>18*kk K*(2*((K+2:ℕ):ℝ)+1)^4
local notation "Kflag"=>fun K:ℕ=>max 4 (max (4*(6*(2*(K+2)+1)^4)) (4*486))
local notation "BrowF"=>36*Kf*(step.L:ℝ)^2*Ggeo
local notation "BcolF"=>36*(Kf/(step.L:ℝ)^2)*Ggeo
local notation "BrowN"=>12*Kn*Ggeo
local notation "BcolN"=>36*Kn*Ggeo
local notation "Cc"=>2*Ccap
local notation "CF"=>fun K:ℕ=>Cc*(3*BcolF*(Real.sqrt (row).cdfine+Ecap)+(Real.sqrt (row).cdout+ECcap)*LfC K)+2*v.bc*LfC K
local notation "CN"=>Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt (row).cdout+ECcap)*1458)+2*v.bc*1458
local notation "CA"=>fun (K:ℕ) (ρowner:ℝ)=>((row).cdout+3*Cc^2*Dcap+
  Cc*(6*BrowF*max (Real.sqrt (row).cdfine) Ecap+12*Wth*BrowN*Real.sqrt step.κ+
  6*max (Real.sqrt (row).cdout) ECcap*(LfR K+2*Wth*4))+2*v.bc*(LfR K+2*Wth*4))*(256*(1+(ρowner+4))^4)
local notation "Kraw"=>(step.L+8*actualOldNativeT0Radius432 step.L step.J:ℕ)
local notation "VC"=>Ccap*v.tc
local notation "Ctrue"=>max (Real.sqrt (row).cdfine+actualOldNativeFineEllCap432 η Ke+36*Kf*Ggeo*Ccap*2/(step.L:ℝ)^2)
  (2*Wth*Real.sqrt step.κ+36*Kn*Ggeo*Ccap*2)
local notation "Ccard"=>max (6*(step.L:ℝ)^4*405^4) (256*203^4)
local notation "c0"=>fun K:ℕ=>actualOldNativeOwnerCountCoefficient432 (row).cdfine v.bf κmin (row).cdout δ Wth (Kflag K)/4

local notation "P0"=>actualOldNativeT0Radius432 step.L step.J
local notation "Prect"=>actualOldNativeLiteralT0RectSide432 step
local notation "Kbox"=>actualOldNativeLiteralT0RectBox432 step
local notation "Dn"=>(2*(Kraw/step.L)+4:ℕ)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "TagB"=>ActualOldNativeT0BondTag432 step.L step.J
local notation "Mread"=>3*((2*((Fintype.card (I×I×FrameOrder)+Fintype.card (I×FrameOrder))*Kraw)+Fintype.card TagB*step.L:ℕ):ℝ)
local notation "Eta0"=>actualOldHistUniformContourWidth432 J0 κmin row/2
local notation "W0"=>2*cchart+cfrozen
local notation "R0"=>3*(Fintype.card HistTwo:ℝ)*Ke*actualOldNativeLiftGeom432 Eta0
local notation "V0"=>(Fintype.card (HistTwo×Fin 3):ℝ)*(Ke*(8/Eta0)*actualOldNativeLiftGeom432 (Eta0/2))*2*W0
local notation "EF"=>max (Real.sqrt (row).cdfine*(96*(2*W0)^2)) (R0*(96*(2*W0)^2)+V0)
local notation "Cα"=>12*(2*(Dn:ℝ)+2)
local notation "EB"=>fun Cd:ℝ=>Real.sqrt step.κ*3*((875*(Kraw:ℝ)^2+38*Kraw)*Cα^2+
      (875*(Kraw:ℝ)^2+38*Kraw)*(Cα+4*W0)^2+
      5*(Kraw:ℝ)*((6*W0)^2+2*(6*W0)*Cα)+Mread*(2*W0)*Cd*Cα)
local notation "CE"=>fun Cd:ℝ=>max EF (EB Cd)

local notation "ρowner"=>(4/5:ℝ)*r
local notation "Tbig"=>Real.exp (-(49:ℝ)/100*s)
local notation "rt"=>actualOldNativeOriginalTailCut432 step.L r
local notation "Dball"=>actualOldNativeOriginalWeakBall432 step.L Kraw r
local notation "δweak"=>actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) Kraw Tbig
local notation "E"=>actualOldNativeAnnularMismatchCap432 step row η Kf Kn Ke Kec Kraw r s
local notation "Bdef"=>actualOldNativeAnnularDefectCap432 step η Kf Kn Kc Kraw r s
structure ActualOldNativeLiteralOwnerScalarPrices432 : Prop where
  hk : 0≤kk Kbox
  hFine : CF Kbox≤v.bf/16
  hNoise : CN/(2*Wth)≤step.κ/16
  hc0 : 0<c0 Kbox
  hρ0 : 0≤ρowner
  hρ : ρowner≤r
  hρBox : ((Kbox+2:ℕ):ℝ)+4≤ρowner
  htT : v.t≤Tbig
  hWT : 2*Wth*v.t≤Tbig
  hLargeFine : CA Kbox ρowner*v.t≤(v.bf/16)*Tbig
  hLargeNoise : CA Kbox ρowner*v.t^2≤(step.κ/16)*Tbig^2
  hFlagSmall : Tbig*(LfR Kbox+4)≤δc
  hrf : step.L*rt≤cut
  hrc : rt≤cut/step.L
  hBall : 3*(cut/step.L)+4*(Kraw/step.L)+10≤Dball
  hf : ((Dball+1+3+(2*step.L+2*Kraw+4)/step.L:ℕ):ℝ)≤ρowner
  hn : ((Dball+1+6:ℕ):ℝ)≤ρowner
  hδweak : 0≤δweak
  hE : 0≤E
  hBdef : 0≤Bdef
  ht : 0<v.t
  hTc : 0≤v.tc
  hTcFit : v.tc≤2*v.t
  hTcSmall : v.tc≤1
  hRatio : (1/2:ℝ)≤v.tc/v.t
  hSmallF : 96*(Prect:ℝ)^10*(2*(δ*v.t))<δF
  hSmallRaw : 3*(Kraw:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kraw Tbig<1
  hPassRaw : 3*(Kraw:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kraw Tbig<δF
  hsmall : 25*(Kraw:ℝ)*δweak<1
  hpassF : 3*(Kraw:ℝ)*δweak<δF
  hpassQ : (25*(Kraw:ℝ)*δweak)^2/2<δQ
  hSelCut : v.rsel*Real.log (2/v.t)≤(step.L:ℝ)*(r-1)
  hEweak : 3*(actualOldNativeMColDiffCap432 step.L (step.L*rt) rt η Kf Kn δweak*
      actualOldNativeE1GlobalCap432 step row η Ke δweak Kraw+
      actualOldNativeMColCap432 step.L η Kf Kn*
        (actualOldNativeE1FineLocalCap432 (row).cdfine η Ke δweak (step.L*rt)+
          actualOldNativeE1NoiseLocalCap432 step.κ δweak Kraw)+
      actualOldNativeE1FineLocalCap432 (row).cdout η Kec δweak rt)≤E
  hBweak : 9*(Ggeo*Hgeo*(5184*Kf^2+1728*Kn^2+6912*Kc^2)*(2/η+2)*δweak*step.L+
      Ggeo*Hgeo*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kc^2)*Real.exp (-(η/2)*(rt:ℝ)))≤Bdef
  hDelay : ((row).cdout*v.tc^4/8+6*VC*E+3*VC^2*Bdef)*(256*(1+(2*r+2))^4)≤c0 Kbox*v.t^2
  hEtay : 0≤CE Cd*v.t^2
  hTruePos : 0≤Ctrue*v.t
  hVC : 0≤VC
  hBudget : actualOldNativeAnnularOwnerCountBudget432 (actualOldNativeAnnularCountConstant432 step.L)
    r v.t v.tc (Ctrue*v.t+CE Cd*v.t^2) (CE Cd*v.t^2) VC E Bdef (row).cdout (c0 Kbox)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeLiteralOwnerScalarPrices432
