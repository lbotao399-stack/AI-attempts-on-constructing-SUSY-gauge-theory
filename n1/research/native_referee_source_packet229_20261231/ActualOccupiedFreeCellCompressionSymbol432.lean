import ActualOccupiedRectangularPhysicalMaps432

/-! Actual free occupied rectangular cell symbol for the smooth
auxiliary column, all L^4 fine aliases, no independent Gram
symbol. The contour comparison uses this exact analytic inverse
on the strip. Actual free flat graph C=0. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
abbrev ActualCellSpin (L:ℕ):=HistAlias L×Fin 4
abbrev ActualCellFinePlus (L:ℕ):={a:ActualCellSpin L // a.2.val<2}
abbrev ActualCellCoarseMinus:={a:Fin 4 // 2≤a.val}
abbrev ActualCellCompression (L:ℕ):=ActualCellFinePlus L⊕ActualCellCoarseMinus

def actualCellCentered (L:ℕ)(r:HistAlias L)(i:Fin 4):ℤ:=
  ((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ)

/-- The analytic alias transform and inverse carry opposite offset
phases. Fine row r, fine column r' gives e^{iq(r-r')}; no conj of
complex p. Color identity is tensored on physical covariantization. -/
def actualCellFineBand (M L:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (p:HistMomentum):Matrix (ActualCellSpin L) (ActualCellSpin L) ℂ:=
  fun a b=>(∑l:HistAlias L,
    let q:=histAliasMomentum L p l
    Complex.exp (Complex.I*∑i,q i*
      ((actualCellCentered L a.1 i-actualCellCentered L b.1 i:ℤ):ℂ))*
    actualRegularBandProjection M hM kind q a.2 b.2)/(L:ℂ)^4

/-- Eq(118.12) from actual four uniform displacement choices,
retaining every choice whose r+m lies in LZ^4. The quotient
is integer on the live term; no arbitrary phase or ceil. -/
def actualCellSmoothColumn (L:ℕ)(p:HistMomentum):
    Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  fun a b=>if a.2=b then
    ((L:ℝ)*Real.sqrt L:ℝ)/(L:ℂ)^16*
    ∑d:ActualSmoothOffsetChoice L,
      if ∀i:Fin 4,(L:ℤ) ∣ actualCellCentered L a.1 i+actualSmoothTotalOffset L d i
      then Complex.exp (Complex.I*∑i,p i*
        (((actualCellCentered L a.1 i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ):ℂ))
      else 0
    else 0

def actualCellAF (L:ℕ)(p:HistMomentum):
    Matrix (ActualCellCompression L) (ActualCellSpin L) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val=b then 1 else 0
  | .inr g=>actualCellSmoothColumn L (-p) b g.val

def actualCellAG (L:ℕ)(p:HistMomentum):
    Matrix (ActualCellCompression L) (Fin 4) ℂ:=
  fun a b=>match a with
  | .inl f=>actualCellSmoothColumn L p f.val b
  | .inr g=>if g.val=b then 1 else 0

/-- Original real positive two-space Gram, analytically continued
by transpose at -p (NOT conjugate transpose at complex p).
The flat curvature graph is zero. -/
def actualCellCompressionGram (M L:ℕ)(hM:0<M)(hL:0<L)
    (p:HistMomentum):Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  let AF:=actualCellAF L p
  let AG:=actualCellAG L p
  let P:=actualCellFineBand M L hM .smooth p
  let H:=actualRegularBandProjection (L*M) (Nat.mul_pos hL hM) .smooth p
  AF*P*(actualCellAF L (-p))ᵀ + AG*(1-H)*(actualCellAG L (-p))ᵀ

/-- Free corrector for the actual Gram contour. Nonzero on its chosen
right-half-plane spectral contour by original curved transfer gap.
No assignment of a pole value by Lean's totalized inverse. -/
def actualCellCompressionResolvent (M L:ℕ)(hM:0<M)(hL:0<L)
    (ζ:ℂ)(p:HistMomentum):Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  (actualCellCompressionGram M L hM hL p - ζ • 1)⁻¹

theorem actualCellCompressionResolvent_exact (M L:ℕ)(hM:0<M)(hL:0<L)
    (ζ:ℂ)(p:HistMomentum)
    (h:IsUnit (actualCellCompressionGram M L hM hL p-ζ • 1)):
    (actualCellCompressionGram M L hM hL p-ζ • 1)*
      actualCellCompressionResolvent M L hM hL ζ p=1:=by
  unfold actualCellCompressionResolvent
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCellCompressionResolvent_exact
