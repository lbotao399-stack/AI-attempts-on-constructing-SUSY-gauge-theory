import ActualOldNativeGroupedBandPaths432

/-! Original free cell resolvent exact source, retain all L^4 alias
phases, original four-draw smooth column and actual transpose at −p.
Native regular band spin matrix rebind; no external fitted corrector.
Actual spectral invertibility condition retained in the exact receiver. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
noncomputable section
abbrev ActualOldNativeCellSpin432 (L:ℕ):=HistAlias L×Fin 4
abbrev ActualOldNativeCellFinePlus432 (L:ℕ):={a:ActualOldNativeCellSpin432 L // a.2.val<2}
abbrev ActualOldNativeCellCoarseMinus432:={a:Fin 4 // 2≤a.val}
abbrev ActualOldNativeCellCompression432 (L:ℕ):=ActualOldNativeCellFinePlus432 L⊕ActualOldNativeCellCoarseMinus432

def actualOldNativeCellCentered432 (L:ℕ)(r:HistAlias L)(i:Fin 4):ℤ:=
  ((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ)

/-- The analytic alias transform and inverse carry opposite offset
phases. Fine row r, fine column r' gives e^{iq(r-r')}; no conj of
complex p. Color identity is tensored on physical covariantization. -/
def actualOldNativeCellFineBand432 (M L:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)
    (p:HistMomentum):Matrix (ActualOldNativeCellSpin432 L) (ActualOldNativeCellSpin432 L) ℂ:=
  fun a b=>(∑l:HistAlias L,
    let q:=histAliasMomentum L p l
    Complex.exp (Complex.I*∑i,q i*
      ((actualOldNativeCellCentered432 L a.1 i-actualOldNativeCellCentered432 L b.1 i:ℤ):ℂ))*
    actualOldNativeRegularBandProjection432 M hM kind q a.2 b.2)/(L:ℂ)^4

/-- Eq(118.12) from actual four uniform displacement choices,
retaining every choice whose r+m lies in LZ^4. The quotient
is integer on the live term; no arbitrary phase or ceil. -/
def actualOldNativeCellSmoothColumn432 (L:ℕ)(p:HistMomentum):
    Matrix (ActualOldNativeCellSpin432 L) (Fin 4) ℂ:=
  fun a b=>if a.2=b then
    ((L:ℝ)*Real.sqrt L:ℝ)/(L:ℂ)^16*
    ∑d:(Fin 4→Fin 4→Fin L),
      if ∀i:Fin 4,(L:ℤ) ∣ actualOldNativeCellCentered432 L a.1 i+actualOldNativeSmoothTotalOffset432 L d i
      then Complex.exp (Complex.I*∑i,p i*
        (((actualOldNativeCellCentered432 L a.1 i+actualOldNativeSmoothTotalOffset432 L d i)/(L:ℤ):ℤ):ℂ))
      else 0
    else 0

def actualOldNativeCellAF432 (L:ℕ)(p:HistMomentum):
    Matrix (ActualOldNativeCellCompression432 L) (ActualOldNativeCellSpin432 L) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val=b then 1 else 0
  | .inr g=>actualOldNativeCellSmoothColumn432 L (-p) b g.val

def actualOldNativeCellAG432 (L:ℕ)(p:HistMomentum):
    Matrix (ActualOldNativeCellCompression432 L) (Fin 4) ℂ:=
  fun a b=>match a with
  | .inl f=>actualOldNativeCellSmoothColumn432 L p f.val b
  | .inr g=>if g.val=b then 1 else 0

/-- Original real positive two-space Gram, analytically continued
by transpose at -p (NOT conjugate transpose at complex p).
The flat curvature graph is zero. -/
def actualOldNativeCellCompressionGram432 (M L:ℕ)(hM:0<M)(hL:0<L)
    (p:HistMomentum):Matrix (ActualOldNativeCellCompression432 L) (ActualOldNativeCellCompression432 L) ℂ:=
  let AF:=actualOldNativeCellAF432 L p
  let AG:=actualOldNativeCellAG432 L p
  let P:=actualOldNativeCellFineBand432 M L hM .smooth p
  let H:=actualOldNativeRegularBandProjection432 (L*M) (Nat.mul_pos hL hM) .smooth p
  AF*P*(actualOldNativeCellAF432 L (-p))ᵀ + AG*(1-H)*(actualOldNativeCellAG432 L (-p))ᵀ

/-- Free corrector for the actual Gram contour. Nonzero on its chosen
right-half-plane spectral contour by original curved transfer gap.
No assignment of a pole value by Lean's totalized inverse. -/
def actualOldNativeCellCompressionResolvent432 (M L:ℕ)(hM:0<M)(hL:0<L)
    (ζ:ℂ)(p:HistMomentum):Matrix (ActualOldNativeCellCompression432 L) (ActualOldNativeCellCompression432 L) ℂ:=
  (actualOldNativeCellCompressionGram432 M L hM hL p - ζ • 1)⁻¹

theorem actualOldNativeCellCompressionResolvent_exact432 (M L:ℕ)(hM:0<M)(hL:0<L)
    (ζ:ℂ)(p:HistMomentum)
    (h:IsUnit (actualOldNativeCellCompressionGram432 M L hM hL p-ζ • 1)):
    (actualOldNativeCellCompressionGram432 M L hM hL p-ζ • 1)*
      actualOldNativeCellCompressionResolvent432 M L hM hL ζ p=1:=by
  unfold actualOldNativeCellCompressionResolvent432
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCellCompressionResolvent_exact432
