import ActualOldSharpNativeChargeContactMove432

/-! Original actual even-six raw same-color ordered spin pairs.
Each physical color summand uses the SAME original vacuum
and exact point-word transformation, not independent measure.
Actual native reflection/exchange yields the finite R† row
mixture at the corresponding physical site. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations
open scoped BigOperators Matrix

def actualOldEvenSpinPairSlots432 {n:ℕ}[NeZero n](x:Site n)(α β:Fin 4)(a:Fin 3):
    Fin 2→Slot n:=fun j=>(x,if j=0 then α else β,a)

def actualOldEvenSpinPairFunctional432(r:ActualU1FiniteRegulator)
    (x:Site r.geometry.n)(α β:Fin 4)(η:ℝ)(z:ℂ):ℂ:=
  ∑a:Fin 3,actualOldSharpComplexPhysicalFunctional432 r
    (actualOldPointWordRequest432 r (actualOldEvenSpinPairSlots432 x α β a)) η z

def actualOldEvenSpinPairMovedFunctional432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    (x:Site r.geometry.n)(α β:Fin 4)(η:ℝ)(z:ℂ):ℂ:=
  ∑a:Fin 3,actualOldSharpComplexPhysicalFunctional432 r
    (actualOldPointWordMovedRequest432 r g (actualOldEvenSpinPairSlots432 x α β a)) η z

theorem actualOldEvenSpinPairFunctionalMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    (x:Site r.geometry.n)(α β:Fin 4)(η:ℝ)(z:ℂ)
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldEvenSpinPairMovedFunctional432 r g x α β η z=
      actualOldEvenSpinPairFunctional432 r x α β η z:=by
  apply Finset.sum_congr rfl
  intro a _
  exact actualOldSharpPointWordMove432 r g (actualOldEvenSpinPairSlots432 x α β a) η z hCount

def actualOldEvenSpinPairMixedRequest432(r:ActualU1FiniteRegulator)
    (R:Matrix (Fin 4) (Fin 4) ℂ)(x:Site r.geometry.n)(α β:Fin 4)(a:Fin 3):
    ActualU1FiniteSourceRequest r where
  degree:=2
  rows:=fun _ j k=>if k.1=x ∧ k.2.2=a then
    (star R) (if j=0 then α else β) k.2.1 else 0

theorem actualOldEvenSpinPairMovedRequestRead432(r:ActualU1FiniteRegulator)
    (g:Symmetry r.geometry.n)(p:Equiv.Perm (Site r.geometry.n))
    (R:Matrix (Fin 4) (Fin 4) ℂ)
    (hV:∀(x y:Site r.geometry.n)(l k:Fin 4)(a b:Fin 3),g.basis.V (x,l,a) (y,k,b)=
      if y=p x∧a=b then R l k else 0)
    (x:Site r.geometry.n)(α β:Fin 4)(a:Fin 3):
    actualOldPointWordMovedRequest432 r g (actualOldEvenSpinPairSlots432 (p x) α β a)=
      actualOldEvenSpinPairMixedRequest432 r R x α β a:=by
  congr
  funext U j k
  rcases k with ⟨y,l,b⟩
  simp only [actualOldPointWordMovedRequest432,actualOldEvenSpinPairSlots432,
    actualOldEvenSpinPairMixedRequest432,Matrix.star_apply,hV]
  by_cases hy:y=x <;> by_cases hb:b=a <;> simp [hy,hb,p.injective.eq_iff]

def actualOldEvenSpinPairMixedFunctional432(r:ActualU1FiniteRegulator)
    (R:Matrix (Fin 4) (Fin 4) ℂ)(x:Site r.geometry.n)(α β:Fin 4)(η:ℝ)(z:ℂ):ℂ:=
  ∑a:Fin 3,actualOldSharpComplexPhysicalFunctional432 r
    (actualOldEvenSpinPairMixedRequest432 r R x α β a) η z

theorem actualOldEvenSpinPairReflection432(r:ActualU1FiniteRegulator)
    (μ:Fin 4)(x:Site r.geometry.n)(α β:Fin 4)(η:ℝ)(z:ℂ):
    actualOldEvenSpinPairMixedFunctional432 r (reflectSpin (clifford μ)) x α β η z=
      actualOldEvenSpinPairFunctional432 r (reverseSite μ x) α β η z:=by
  rw [←actualOldEvenSpinPairFunctionalMove432 r (reflection μ) (reverseSite μ x) α β η z
    (fun U=>actualOldNativeMirrorCount432 η U μ)]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualOldEvenSpinPairMovedRequestRead432 r (reflection μ) (reversePerm μ)
    (reflectSpin (clifford μ)) (actualOldMirrorSpinEntry432 μ) x α β a]

theorem actualOldEvenSpinPairExchange432(r:ActualU1FiniteRegulator){i j:Fin 4}(h:i≠j)
    (x:Site r.geometry.n)(α β:Fin 4)(η:ℝ)(z:ℂ):
    actualOldEvenSpinPairMixedFunctional432 r (reflectSpin (bisector h)) x α β η z=
      actualOldEvenSpinPairFunctional432 r (relabel (Equiv.swap i j) x) α β η z:=by
  rw [←actualOldEvenSpinPairFunctionalMove432 r (exchangeAxes h) (relabel (Equiv.swap i j) x)
    α β η z (fun U=>actualOldNativeRenameCount432 η U (Equiv.swap i j))]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualOldEvenSpinPairMovedRequestRead432 r (exchangeAxes h) (siteAxes (Equiv.swap i j))
    (reflectSpin (bisector h)) (actualOldExchangeSpinEntry432 h) x α β a]

end
end XuGap
