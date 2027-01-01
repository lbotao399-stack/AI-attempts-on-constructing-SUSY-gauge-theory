import ActualOccupiedFreeCellCompressionSymbol432

/-! Actual covariant free compression resolvent on the physical
mixed fine+/coarse− codomain. The actual cell root, centered
residue, physical cover displacement and color slots are determined
by genuine author indices. No independent corrector matrix.
Countable Fourier displacement labels retained. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open OriginalActualCompletePathMatrix948
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualCompressionCellCoord (L:ℕ)(i:ActualCompressionCodomain N M):Paper.Lattice M:=
  match i with
  | .inl a=>fun μ=>(((slotEquiv N).symm a.val).1 μ).val/L
  | .inr b=>((slotEquiv M).symm b.val).1

def actualCompressionCellIndex (L:ℕ)(hL:0<L)(i:ActualCompressionCodomain N M):
    ActualCellCompression L:=
  match i with
  | .inl a=>.inl ⟨(fun μ=>⟨(((slotEquiv N).symm a.val).1 μ).val%L,Nat.mod_lt _ hL⟩,
                  ((slotEquiv N).symm a.val).2.1),a.property⟩
  | .inr b=>.inr ⟨((slotEquiv M).symm b.val).2.1,b.property⟩

def actualCompressionFineSite (L:ℕ)(i:ActualCompressionCodomain N M):Paper.Lattice N:=
  match i with
  | .inl a=>((slotEquiv N).symm a.val).1
  | .inr b=>actualSmoothRoot L ((slotEquiv M).symm b.val).1

def actualCompressionColour (i:ActualCompressionCodomain N M):Fin 3:=
  match i with
  | .inl a=>((slotEquiv N).symm a.val).2.2
  | .inr b=>((slotEquiv M).symm b.val).2.2

def actualCompressionOffset (L:ℕ)(hL:0<L)(i:ActualCompressionCodomain N M):LiftVector:=
  match actualCompressionCellIndex L hL i with
  | .inl a=>actualCellCentered L a.val.1
  | .inr _=>0

/-- Actual lift from row fine point to column fine point. This
formula is oblivious to periodic endpoint identification; the
endpoint condition is separately tested. -/
def actualCompressionLift (L:ℕ)(hL:0<L)
    (i j:ActualCompressionCodomain N M)(z:LiftVector):LiftVector:=
  fun μ=>(L:ℤ)*z μ+actualCompressionOffset L hL j μ-
    actualCompressionOffset L hL i μ

def actualCellResolventFourier (W L:ℕ)(hW:0<W)(hL:0<L)(ζ:ℂ)
    (z:LiftVector)(i j:ActualCellCompression L):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualCellCompressionResolvent W L hW hL ζ (fun μ=>(p μ:ℂ)) i j

/-- The actual free inverse corrector lift on the raw physical
clipped compatible matter links. A canonical common order is fixed
for compression products; the original approximate inverse proof
allows this choice (the band itself used all orders). -/
def actualPhysicalCellCorrectorCoeff (W L:ℕ)(hW:0<W)(hL:0<L)
    (ζ:ℂ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (i j:ActualCompressionCodomain N M)(z:LiftVector):ℂ:=
  let route:=canonicalRoute (actualCompressionLift L hL i j z)
  if actualOccupiedPaperRouteEnd (actualCompressionFineSite L i) route=
      actualCompressionFineSite L j then
    actualCellResolventFourier W L hW hL ζ z
      (actualCompressionCellIndex L hL i) (actualCompressionCellIndex L hL j)*
    actualOccupiedPaperAP cut (actualCompressionFineSite L i) route*
    Paper.adjoint (actualOccupiedPaperTransport Vf (actualCompressionFineSite L i) route)
      (actualCompressionColour i) (actualCompressionColour j)
  else 0

/-- Actual first doubled physical links: the same matter lift
and spin seam, while each step reads its two literal physical
positive links. No invented MID Haar sample. -/
def actualPhysicalFirstCellCorrectorCoeff (W L:ℕ)(hW:0<W)(hL:0<L)
    (ζ:ℂ)(Vf:Paper.GaugeField (N*2))(cut:Paper.Lattice N)
    (i j:ActualCompressionCodomain N M)(z:LiftVector):ℂ:=
  let route:=canonicalRoute (actualCompressionLift L hL i j z)
  if actualOccupiedPaperRouteEnd (actualCompressionFineSite L i) route=
      actualCompressionFineSite L j then
    actualCellResolventFourier W L hW hL ζ z
      (actualCompressionCellIndex L hL i) (actualCompressionCellIndex L hL j)*
    actualOccupiedPaperAP cut (actualCompressionFineSite L i) route*
    Paper.adjoint (actualOccupiedPaperTransport Vf (Paper.fineSite (actualCompressionFineSite L i))
      (actualDoubledMatterPath route)) (actualCompressionColour i) (actualCompressionColour j)
  else 0

def actualPhysicalCellCorrector (W L:ℕ)(hW:0<W)(hL:0<L)
    (ζ:ℂ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N):
    Matrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M) ℂ:=
  fun i j=>∑'z:LiftVector,actualPhysicalCellCorrectorCoeff W L hW hL ζ Vf cut i j z

def actualPhysicalCellCorrectorFinite (W L:ℕ)(hW:0<W)(hL:0<L)
    (ζ:ℂ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)(R:ℕ)(a:ℝ):
    PathMatrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M) where
  Path _ _:=Fin 4→Fin (2*R+1)
  finite _ _:=inferInstance
  coef i j z:=actualPhysicalCellCorrectorCoeff W L hW hL ζ Vf cut i j (boundedLiftVector R z)
  weight i j z:=Real.exp (a*(canonicalRoute
    (actualCompressionLift L hL i j (boundedLiftVector R z))).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

end Step17Source.Occupied.Marked
