import ActualChronologicalWickRouteJoin432
import ActualHardTwoDiagonalHistorySymbol432
import OriginalOccupiedBandBilinearPole851
import OriginalActualPhysicalFlatSymbolEntry851
import ActualBareWilsonGroupedSign432

/-! Original occupied Bands (1)--(5) and (118.6): exact pole-regularized
flat physical spin symbol and literal covariant Fourier path coefficient.
Both declared histories have their own theta/box powers; the author
gamma/Γ convention and actual stored AP cut are preserved.
Source-only; uniform analytic strip is separate original source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.OriginalOccupiedBandBilinearPole851
  XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped Matrix BigOperators

inductive ActualOccupiedColumnKind
  | measured
  | smooth

def actualBandBoxPower : ActualOccupiedColumnKind→ℕ
  | .measured=>1
  | .smooth=>4

def actualBandTheta (M:ℕ):ActualOccupiedColumnKind→ℂ
  | .measured=>2/(M+1:ℂ)
  | .smooth=>1/(M:ℂ)

def actualBandK (q:HistMomentum):ℂ:=-1+∑i,1-Complex.cos (q i)
def actualBandOmega (q:HistMomentum):ℂ:=
  Complex.sqrt (actualBandK q^2+∑i,Complex.sin (q i)^2)

def actualBandAliasVector (M:ℕ)(kind:ActualOccupiedColumnKind)
    (q:HistMomentum)(i:Fin 4):ℂ:=
  actualBandTheta M kind*histBox M q^(2*actualBandBoxPower kind)*
    Complex.sin (q i)/(actualBandOmega q+actualBandK q)

def actualBandNonprincipal (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (p:HistMomentum):Fin 4→ℂ:=fun i=>
  ∑r∈Finset.univ.erase (histPrincipalAlias M hM),
     actualBandAliasVector M kind (histAliasMomentum M p r) i

def actualBandD (M:ℕ)(p:HistMomentum):ℂ:=
  (M:ℂ)^2*(actualBandOmega (histScale M p)+actualBandK (histScale M p))
def actualBandA (M:ℕ)(kind:ActualOccupiedColumnKind)(p:HistMomentum):ℂ:=
  (M:ℂ)*actualBandTheta M kind*histBox M (histScale M p)^(2*actualBandBoxPower kind)
def actualBandd (M:ℕ)(p:HistMomentum):Fin 4→ℂ:=fun i=>
  (M:ℂ)*Complex.sin (histScale M p i)
def actualBandW (M:ℕ)(p:HistMomentum):ℂ:=
  actualBandOmega (histScale M p)-actualBandK (histScale M p)
def actualBandH (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)(p:HistMomentum):ℂ:=
  denominator (actualBandD M p) (actualBandA M kind p) (actualBandW M p)
    (actualBandNonprincipal M hM kind p) (actualBandd M p)
def actualBandNum (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)(p:HistMomentum):Fin 4→ℂ:=
  numerator (actualBandD M p) (actualBandA M kind p)
    (actualBandNonprincipal M hM kind p) (actualBandd M p)

/-- Regular involution 2P_M−1, including p=0. It uses H rather than
a division by the principal Wilson pole D. Actual physical momentum
cube and odd measured/smooth widths; uniform H≠0 from Bands §2. -/
def actualRegularBandSymbol (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  let f:=actualBandD M p/actualBandH M hM kind p
  let u:=fun i=>actualBandNum M hM kind p i/actualBandH M hM kind p
  Paper.gammaFive * ((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
     (2*Complex.I) • ∑i,u i • Paper.gamma i)

def actualRegularBandProjection (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  (1/2:ℂ) • (1+actualRegularBandSymbol M hM kind p)

theorem actualRegularBandOrigin_fromScalars (M:ℕ)(hM:0<M)
    (kind:ActualOccupiedColumnKind)
    (hD:actualBandD M 0=0)(hH:actualBandH M hM kind 0≠0)
    (hNum:actualBandNum M hM kind 0=0):
    actualRegularBandSymbol M hM kind 0= -Paper.gammaFive:=by
  simp [actualRegularBandSymbol,hD,hNum]

/-- One literal signed COVER displacement Fourier coefficient; unlike
gauge-row coefficient it remains complex (spin reality is not
entrywise scalar reality). No torus normalization or alias factor
inserted into the inverse Fourier integral. -/
def actualOccupiedSpinFourier
    (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)(z:LiftVector)
    (a b:Fin 4):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualRegularBandSymbol M hM kind (fun i=>(p i:ℂ)) a b

variable {N:ℕ+}

/-- Actual equal-order coordinate path, not torus shortest lift,
and every permutation retained once in the average. -/
def actualOccupiedOrderedRoute (z:LiftVector)(π:Equiv.Perm (Fin 4)):List Step:=
  axisRoute (π 0) (z (π 0))++axisRoute (π 1) (z (π 1))++
  axisRoute (π 2) (z (π 2))++axisRoute (π 3) (z (π 3))

def actualOccupiedPaperEnd (x:Paper.Lattice N)(s:Step):Paper.Lattice N:=
  match s with
  | .inl i=>x+Paper.unitStep i
  | .inr i=>x-Paper.unitStep i

def actualOccupiedPaperRouteEnd (x:Paper.Lattice N):List Step→Paper.Lattice N
  | []=>x
  | s::q=>actualOccupiedPaperRouteEnd (actualOccupiedPaperEnd x s) q

def actualOccupiedPaperPositiveRead (x:Paper.Lattice N)(s:Step):
    Paper.Lattice N × Fin 4:=
  match s with
  | .inl i=>(x,i)
  | .inr i=>(x-Paper.unitStep i,i)

def actualOccupiedPaperReadList (x:Paper.Lattice N):List Step→List (Paper.Lattice N×Fin 4)
  | []=>[]
  | s::q=>actualOccupiedPaperPositiveRead x s::
      actualOccupiedPaperReadList (actualOccupiedPaperEnd x s) q

def actualOccupiedPaperTransport (U:Paper.GaugeField N)(x:Paper.Lattice N):
    List Step→Paper.SU2
  | []=>1
  | s::q=>
      (match s with
       | .inl i=>U (x,i)
       | .inr i=>(U (x-Paper.unitStep i,i))⁻¹) *
      actualOccupiedPaperTransport U (actualOccupiedPaperEnd x s) q

/-- The exact author AP hop convention crossing the stored cut, in
both directions. For inverse direction the predecessor decides sign.
Windings are not erased when endpoints coincide periodically. -/
def actualOccupiedPaperAP (cut x:Paper.Lattice N):List Step→ℂ
  | []=>1
  | s::q=>
      (let e:=actualOccupiedPaperPositiveRead x s
       if e.1 e.2=cut e.2 then -1 else 1) *
      actualOccupiedPaperAP cut (actualOccupiedPaperEnd x s) q

/-- Actual countable primitive path on physical spin/color/site roster.
A displacement and coordinate order select ONE coefficient of the
transported free involution. The AP sign occurs exactly here. -/
abbrev ActualOccupiedFourierPath := LiftVector×Equiv.Perm (Fin 4)

def actualOccupiedBandPathCoeff (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (x y:Paper.Component N)(p:ActualOccupiedFourierPath):ℂ:=
  let route:=actualOccupiedOrderedRoute p.1 p.2
  if actualOccupiedPaperRouteEnd x.1 route=y.1 then
    actualOccupiedSpinFourier M hM kind p.1 x.2.1 y.2.1/24*
      actualOccupiedPaperAP cut x.1 route*
      Paper.adjoint (actualOccupiedPaperTransport U x.1 route) x.2.2 y.2.2
  else 0

/-- Genuine finite subroster of the full actual covariantized
involution. Use as finite path partial sum, not exact projection. -/
def actualOccupiedBandFinitePaths (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(R:ℕ)(a:ℝ):
    OriginalActualCompletePathMatrix948.PathMatrix (Paper.Component N) (Paper.Component N) where
  Path _ _ := (Fin 4→Fin (2*R+1))×Equiv.Perm (Fin 4)
  finite _ _ := inferInstance
  coef x y p := actualOccupiedBandPathCoeff M hM kind U cut x y (boundedLiftVector R p.1,p.2)
  weight _ _ p:=Real.exp (a*(actualOccupiedOrderedRoute (boundedLiftVector R p.1) p.2).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRegularBandOrigin_fromScalars
