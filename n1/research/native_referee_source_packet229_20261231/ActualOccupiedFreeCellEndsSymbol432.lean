import ActualOccupiedPhysicalWickPrimitiveBank432

/-! Literal free occupied sharp ends on same smooth cell symbol.
Do not take the absolute raw factorized KT product for the O(L^-3/2)
fine end price: subtract its full flat product by true lift then
add these exact direct free end Fourier coefficients once.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
variable (W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum)

def actualCellCoarseBand:Matrix (Fin 4) (Fin 4) ℂ:=
  actualRegularBandProjection (L*W) (Nat.mul_pos hL hW) .smooth p

def actualCellKrow:Matrix (ActualCellSpin L) (ActualCellCompression L) ℂ:=
  actualCellFineBand W L hW .smooth p*(actualCellAF L (-p))ᵀ*
    actualCellCompressionResolvent W L hW hL 0 p

def actualCellTrow:Matrix (Fin 4) (ActualCellCompression L) ℂ:=
  (1-actualCellCoarseBand W L hW hL p)*(actualCellAG L (-p))ᵀ*
    actualCellCompressionResolvent W L hW hL 0 p

def actualCellParticleEndSymbol:Matrix (Fin 4) (ActualCellSpin L) ℂ:=
  actualCellTrow W L hW hL p*actualCellAF L p

def actualCellHoleEndSymbol:Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  actualCellKrow W L hW hL p*actualCellAG L p*actualCellCoarseBand W L hW hL p

def actualCellInternalSymbol:Matrix (ActualCellSpin L) (ActualCellSpin L) ℂ:=
  actualCellKrow W L hW hL p*actualCellAF L p

end Step17Source.Occupied.Marked
