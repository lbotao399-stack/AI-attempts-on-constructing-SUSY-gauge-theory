import ActualOccupiedCountableColourPath432

/-! Actual occupied countable primitive spin/site path bank with grouped
3×3 colour from the directly evaluated band / grouped correction above.
Native ordinary and actual first hard physical stored-link read
registrations differ; coarse scale lengths count in fine units.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix

abbrev SpinSite (N:ℕ+):=Paper.Lattice N×Fin 4
variable {N:ℕ+}{Read:Type}

def actualBandBlockCoeff (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath):ActualColorBlock:=
  let route:=actualOccupiedOrderedRoute p.1 p.2
  if actualOccupiedPaperRouteEnd x.1 route=y.1 then
    (actualOccupiedSpinFourier W hW kind p.1 x.2 y.2/24*
      actualOccupiedPaperAP cut x.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport U x.1 route)
  else 0

def actualBandBlockErrorCoeff (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):ActualColorBlock:=
  if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1 then
    (actualOccupiedSpinFourier W hW kind p.1.1.1 x.2 p.2*
      actualOccupiedSpinFourier W hW kind p.1.2.1 p.2 y.2/(24:ℂ)^2*
      actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p.1)) •
      actualBandCappedDifference U x.1 η K p.1
  else 0

/-- Physical read conversion is a literal list: for a first MID
stored link it is its two actual hard physical stored links.
No independent MID Haar integration is inserted by this bank. -/
def actualBandColorTransportBank (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedFourierPath
  coeff:=actualBandBlockCoeff W hW kind U cut
  lift _ _ p:=fun μ=>(stride:ℤ)*p.1 μ
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualOccupiedOrderedRoute p.1 p.2)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualBandColorErrorBank (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedTwoBandPaths×Fin 4
  coeff:=actualBandBlockErrorCoeff W hW kind U cut η K
  lift _ _ p:=fun μ=>(stride:ℤ)*actualBandTotalLift p.1 μ
  reads x _ p:=(actualBandGroupedReadList x.1 p.1).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*((actualBandJoinedRoute p.1).length+
      (actualBandComparisonRoute p.1).length))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualBandColorProjectionBank (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualBandColorTransportBank W hW kind U cut readMap stride a
  let E:=actualBandColorErrorBank W hW kind U cut η K readMap stride a
  ActualCountableColorPath.scale (1/2:ℂ) (ActualCountableColorPath.add
    ActualCountableColorPath.one
    (ActualCountableColorPath.mul A
       (ActualCountableColorPath.series actualBandBinomialCoefficient
          (ActualCountableColorPath.pow E))))

theorem actualBandBlockCoeff_entry (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath)(a b:Fin 3):
    actualBandBlockCoeff W hW kind U cut x y p a b=
      actualOccupiedBandPathCoeff W hW kind U cut (x.1,x.2,a) (y.1,y.2,b) p:=by
  simp [actualBandBlockCoeff,actualOccupiedBandPathCoeff,Matrix.smul_apply]

theorem actualBandBlockErrorCoeff_entry (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)(x y:SpinSite N)
    (p:ActualOccupiedTwoBandPaths×Fin 4)(a b:Fin 3):
    actualBandBlockErrorCoeff W hW kind U cut η K x y p a b=
      actualBandGroupedSquareCoeff W hW kind U cut η K (x.1,x.2,a) (y.1,y.2,b) p.1 p.2:=by
  simp [actualBandBlockErrorCoeff,actualBandGroupedSquareCoeff,Matrix.smul_apply]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBandBlockCoeff_entry
#print axioms Step17Source.Occupied.Marked.actualBandBlockErrorCoeff_entry
