import ActualHardTwoDiagonalHistorySymbol432
import OriginalOccupiedBandBilinearPole851
import OriginalActualPhysicalFlatSymbolEntry851
import Mathlib.Analysis.RCLike.Sqrt
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalOccupiedBandBilinearPole851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
inductive ActualOldNativeColumnKind432
  | measured
  | smooth

def actualOldNativeBandBoxPower432 : ActualOldNativeColumnKind432→ℕ
  | .measured=>1
  | .smooth=>4

def actualOldNativeBandTheta432 (M:ℕ):ActualOldNativeColumnKind432→ℂ
  | .measured=>2/(M+1:ℂ)
  | .smooth=>1/(M:ℂ)

def actualOldNativeBandK432 (q:HistMomentum):ℂ:=-1+∑i,(1-Complex.cos (q i))
def actualOldNativeBandOmega432 (q:HistMomentum):ℂ:=
  Complex.sqrt (actualOldNativeBandK432 q^2+∑i,Complex.sin (q i)^2)

def actualOldNativeBandAliasVector432 (M:ℕ)(kind:ActualOldNativeColumnKind432)
    (q:HistMomentum)(i:Fin 4):ℂ:=
  actualOldNativeBandTheta432 M kind*histBox M q^(2*actualOldNativeBandBoxPower432 kind)*
    Complex.sin (q i)/(actualOldNativeBandOmega432 q+actualOldNativeBandK432 q)

def actualOldNativeBandNonprincipal432 (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)
    (p:HistMomentum):Fin 4→ℂ:=fun i=>
  ∑r∈Finset.univ.erase (histPrincipalAlias M hM),
     actualOldNativeBandAliasVector432 M kind (histAliasMomentum M p r) i

def actualOldNativeBandD432 (M:ℕ)(p:HistMomentum):ℂ:=
  (M:ℂ)^2*(actualOldNativeBandOmega432 (histScale M p)+actualOldNativeBandK432 (histScale M p))
def actualOldNativeBandA432 (M:ℕ)(kind:ActualOldNativeColumnKind432)(p:HistMomentum):ℂ:=
  (M:ℂ)*actualOldNativeBandTheta432 M kind*histBox M (histScale M p)^(2*actualOldNativeBandBoxPower432 kind)
def actualOldNativeBandd432 (M:ℕ)(p:HistMomentum):Fin 4→ℂ:=fun i=>
  (M:ℂ)*Complex.sin (histScale M p i)
def actualOldNativeBandW432 (M:ℕ)(p:HistMomentum):ℂ:=
  actualOldNativeBandOmega432 (histScale M p)-actualOldNativeBandK432 (histScale M p)
def actualOldNativeBandH432 (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)(p:HistMomentum):ℂ:=
  denominator (actualOldNativeBandD432 M p) (actualOldNativeBandA432 M kind p) (actualOldNativeBandW432 M p)
    (actualOldNativeBandNonprincipal432 M hM kind p) (actualOldNativeBandd432 M p)
def actualOldNativeBandNum432 (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)(p:HistMomentum):Fin 4→ℂ:=
  numerator (actualOldNativeBandD432 M p) (actualOldNativeBandA432 M kind p)
    (actualOldNativeBandNonprincipal432 M hM kind p) (actualOldNativeBandd432 M p)

/-- Regular involution 2P_M−1, including p=0. It uses H rather than
a division by the principal Wilson pole D. Actual physical momentum
cube and odd measured/smooth widths; uniform H≠0 from Bands §2. -/
def actualOldNativeRegularBandSymbol432 (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  let f:=actualOldNativeBandD432 M p/actualOldNativeBandH432 M hM kind p
  let u:=fun i=>actualOldNativeBandNum432 M hM kind p i/actualOldNativeBandH432 M hM kind p
  gradingSpin * ((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
     (2*Complex.I) • ∑i,u i • gammaSpin i)

def actualOldNativeRegularBandProjection432 (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  (1/2:ℂ) • (1+actualOldNativeRegularBandSymbol432 M hM kind p)

theorem actualOldNativeRegularBandOrigin_fromScalars432 (M:ℕ)(hM:0<M)
    (kind:ActualOldNativeColumnKind432)
    (hD:actualOldNativeBandD432 M 0=0)(hH:actualOldNativeBandH432 M hM kind 0≠0)
    (hNum:actualOldNativeBandNum432 M hM kind 0=0):
    actualOldNativeRegularBandSymbol432 M hM kind 0= -gradingSpin:=by
  simp [actualOldNativeRegularBandSymbol432,hD,hNum]

/-- One literal signed COVER displacement Fourier coefficient; unlike
gauge-row coefficient it remains complex (spin reality is not
entrywise scalar reality). No torus normalization or alias factor
inserted into the inverse Fourier integral. -/
def actualOldNativeOccupiedSpinFourier432
    (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)(z:LiftVector)
    (a b:Fin 4):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualOldNativeRegularBandSymbol432 M hM kind (fun i=>(p i:ℂ)) a b


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegularBandProjection432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOccupiedSpinFourier432
