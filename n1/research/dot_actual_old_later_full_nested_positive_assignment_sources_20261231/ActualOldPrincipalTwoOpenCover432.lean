import ActualOrdinaryCumulativeCell432
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Literal actual ordinary cumulative free two-open-end COVER
source. A physical fine endpoint x is split into centered parent
and exact remainder on the integer lift (not a wrapped torus
representative). Native finite-period free bank uses the same
cell index and Fourier coefficient, with AP restored once only
on its physical periodization. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix
noncomputable section

abbrev ActualOldSpinColor432:=Fin 4×Fin 3

def actualOldCoverParent432 (s:ActualSmoothOccupiedStep)(x:LiftVector):LiftVector:=
  fun i=>(x i+(((s.L-1)/2:ℕ):ℤ))/(s.L:ℤ)

def actualOldCoverOffsetIndex432 (s:ActualSmoothOccupiedStep)(x:LiftVector):HistAlias s.L:=
  fun i=>⟨((x i+(((s.L-1)/2:ℕ):ℤ))%(s.L:ℤ)).toNat,by
    have hL:0<(s.L:ℤ):=by exact_mod_cast s.positive
    have h0:=Int.emod_nonneg (x i+(((s.L-1)/2:ℕ):ℤ)) hL.ne'
    have h1:=Int.emod_lt_of_pos (x i+(((s.L-1)/2:ℕ):ℤ)) hL
    omega⟩

/-- Exact lift decomposition x=L X+r; the same centered
r used in the actual cell symbol and actual free lift. -/
theorem actualOldCoverParentOffset432 (s:ActualSmoothOccupiedStep)(x:LiftVector)(i:Fin 4):
    (s.L:ℤ)*actualOldCoverParent432 s x i+
      actualCellCentered s.L (actualOldCoverOffsetIndex432 s x) i=x i:=by
  let c:ℤ:=(((s.L-1)/2:ℕ):ℤ)
  have hL:0<(s.L:ℤ):=by exact_mod_cast s.positive
  have hm:0≤(x i+c)%(s.L:ℤ):=Int.emod_nonneg _ hL.ne'
  unfold actualOldCoverParent432 actualOldCoverOffsetIndex432 actualCellCentered
  dsimp
  rw [Int.toNat_of_nonneg hm]
  have h:=Int.emod_add_ediv (x i+c) (s.L:ℤ)
  omega

/-- The native particle end bank is already the adjointed
coarse-to-fine end of the original graph derivative. Its
Fourier displacement is parent(x)-coarse, with literal
cell index and spin-color identity. -/
def actualOldCoverParticleRead432 (hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep)(X x:LiftVector)
    (a b:ActualOldSpinColor432):ℂ:=
  if a.2=b.2 then actualFreeEndFourier (actualSmoothHistoryCellEp hs s)
      (fun i=>actualOldCoverParent432 s x i-X i) a.1
      (actualOldCoverOffsetIndex432 s x,b.1)
  else 0

/-- Actual fine-to-coarse hole end on the same cover. -/
def actualOldCoverHoleRead432 (hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep)(x Y:LiftVector)
    (a b:ActualOldSpinColor432):ℂ:=
  if a.2=b.2 then actualFreeEndFourier (actualSmoothHistoryCellEh hs s)
      (fun i=>Y i-actualOldCoverParent432 s x i)
      (actualOldCoverOffsetIndex432 s x,a.1) b.1
  else 0

/-- True cumulative positive free band Fourier coefficient
on spin×color, using the exact analytic symbol of this history. -/
def actualOldCoverBandFourier432 (hs:List ActualSmoothOccupiedStep)(z:LiftVector):
    Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ:=
  fun a b=>if a.2=b.2 then actualFreeEndFourier
    (actualSmoothHistoryProjection hs) z a.1 b.1 else 0

def actualOldCoverBandComplementFourier432 (hs:List ActualSmoothOccupiedStep)(z:LiftVector):
    Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ:=
  (if z=0 then 1 else 0)-actualOldCoverBandFourier432 hs z

/-- The actual incoming translation-aligned signed two-leg
source k is supplied by its real physical occurrence roster.
Project it by the same cumulative fine band on the full
cover. No finite truncation replaces the moment source. -/
def actualOldCoverProjectedTwoLeg432 (hs:List ActualSmoothOccupiedStep)
    (k:LiftVector→Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ)
    (z:LiftVector):Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ:=
  ∑' uv:LiftVector×LiftVector,
    actualOldCoverBandComplementFourier432 hs uv.1*k uv.2*
      actualOldCoverBandFourier432 hs (z-uv.1-uv.2)

def actualOldCoverUnit432 (i:Fin 4):LiftVector:=fun j=>if j=i then 1 else 0

/-- Exact actual hole first-order remainder in the full
cover displacement, before the original two-path
difference expansion and summation by parts. -/
def actualOldCoverHoleRemainder432 (hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep)(x z Y:LiftVector)
    (a b:ActualOldSpinColor432):ℂ:=
  actualOldCoverHoleRead432 hs s (x+z) Y a b-
    actualOldCoverHoleRead432 hs s x Y a b-
    ∑i:Fin 4,(z i:ℂ)*(actualOldCoverHoleRead432 hs s (x+actualOldCoverUnit432 i) Y a b-
      actualOldCoverHoleRead432 hs s x Y a b)

end
end Step17Source.Occupied.Marked
