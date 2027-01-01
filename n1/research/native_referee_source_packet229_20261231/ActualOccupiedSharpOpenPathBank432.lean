import ActualOccupiedFreeCellEndsSymbol432

/-! Sharp actual open paths = direct free end Fourier source plus
actual grouped difference from its full flat expression. Keep
raw factorized products for exact signs, but their absolute norm
is NOT used in place of original CL^-3/2 free open estimate.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

def actualFineCellIndex (L:ℕ)(hL:0<L)(x:SpinSite N):ActualCellSpin L:=
  (fun i=>⟨(x.1 i).val%L,Nat.mod_lt _ hL⟩,x.2)

def actualFreeEndLift (L:ℕ)(hL:0<L)(x:SpinSite N)(d:LiftVector)(particle:Bool):
    LiftVector:=
  fun i=>(L:ℤ)*d i+(if particle then 1 else -1)*
    actualCellCentered L (actualFineCellIndex L hL x).1 i

def actualFreeEndFourier {I J:Type}
    (F:HistMomentum→Matrix I J ℂ)(d:LiftVector)(i:I)(j:J):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p d:ℂ))*
      F (fun μ=>(p μ:ℂ)) i j

def actualFreeParticleEndBank (W L:ℕ)(hW:0<W)(hL:0<L)
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite N) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=actualSmoothRoot L i.1
    let route:=canonicalRoute (actualFreeEndLift L hL j d true)
    if actualOccupiedPaperRouteEnd x route=j.1 then
      (actualFreeEndFourier (actualCellParticleEndSymbol W L hW hL) d i.2
        (actualFineCellIndex L hL j)*actualOccupiedPaperAP cut x route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn x route)
    else 0
  lift i j d:=actualFreeEndLift L hL j d true
  reads i j d:=(actualOccupiedPaperReadList (actualSmoothRoot L i.1)
    (canonicalRoute (actualFreeEndLift L hL j d true))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift L hL j d true)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFreeHoleEndBank (W L:ℕ)(hW:0<W)(hL:0<L)
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let route:=canonicalRoute (actualFreeEndLift L hL i d false)
    if actualOccupiedPaperRouteEnd i.1 route=actualSmoothRoot L j.1 then
      (actualFreeEndFourier (actualCellHoleEndSymbol W L hW hL) d
        (actualFineCellIndex L hL i) j.2*actualOccupiedPaperAP cut i.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn i.1 route)
    else 0
  lift i j d:=actualFreeEndLift L hL i d false
  reads i j d:=(actualOccupiedPaperReadList i.1
    (canonicalRoute (actualFreeEndLift L hL i d false))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift L hL i d false)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

/-- Pair raw product path with its complete flat product path,
and transport the flat block along the true same lifted route.
At zero wave raw flat expression is EXACT free end by the
same compression. Actual full path support includes direct read. -/
def actualGroupedEndDifference {I J:Type}
    (raw flat:ActualCountableColorPath I J Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (site:I→Paper.Lattice N)(Vcolumn:Paper.GaugeField N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath I J Read where
  Path:=raw.Path
  coeff i j p:=raw.coeff i j p-flat.coeff i j (shape i j p)*
    Paper.adjoint (actualOccupiedPaperTransport Vcolumn (site i)
       (canonicalRoute (raw.lift i j p)))
  lift:=raw.lift
  reads i j p:=raw.reads i j p++(actualOccupiedPaperReadList (site i)
       (canonicalRoute (raw.lift i j p))).flatMap readF
  weight i j p:=raw.weight i j p*Real.exp (a*(canonicalRoute (raw.lift i j p)).length)
  weight_nonneg i j p:=mul_nonneg (raw.weight_nonneg i j p) (Real.exp_pos _).le

def actualFirstSharpPhysicalWickPrimitives
    (L:ℕ)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(z:ℂ):
    ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualFirstPhysicalWickPrimitives L hL Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC z
  let flat:=actualFirstPhysicalWickPrimitives L hL (fun _=>1) (fun _=>1) (fun _=>1)
       cutF cutC η K a readF readColumn readC 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot L i.1) Vcolumn readColumn a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst Vcolumn readColumn a
  {raw with Ep:=(actualFreeParticleEndBank 1 L (by decide) hL Vcolumn cutF readColumn a).add ep,
            Eh:=(actualFreeHoleEndBank 1 L (by decide) hL Vcolumn cutF readColumn a).add eh}

def actualOrdinarySharpPhysicalWickPrimitives
    (W L:ℕ)(hW:0<W)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)(z:ℂ):
    ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualOrdinaryPhysicalWickPrimitives W L hW hL Vf Vcolumn Ustar cutF cutC η K a
    readF readColumn readC Gin z
  let flat:=actualOrdinaryPhysicalWickPrimitives W L hW hL (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a readF readColumn readC (Gin.scale 0) 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot L i.1) Vcolumn readColumn a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst Vcolumn readColumn a
  {raw with Ep:=(actualFreeParticleEndBank W L hW hL Vcolumn cutF readColumn a).add ep,
            Eh:=(actualFreeHoleEndBank W L hW hL Vcolumn cutF readColumn a).add eh}

end Step17Source.Occupied.Marked
