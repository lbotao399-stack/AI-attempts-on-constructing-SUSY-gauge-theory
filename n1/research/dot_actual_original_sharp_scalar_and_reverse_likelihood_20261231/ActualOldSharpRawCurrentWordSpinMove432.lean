import ActualOldSharpRawCurrentRowsSpinMove432

/-! Literal original full ordered raw curvature/current word:
every actual source keeps its own site, trace/current type,
direction and spin row. Native reflection/exchange source
transform uses the deterministic corresponding spin mixture
at the same x and no extra scalar weight. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators

def actualOldRawCurrentReflectedRead432 {n:ℕ}[NeZero n](μ:Fin 4)
    (U:Config n)(a:ActualOldRawCurrentLabel432 n):Slot n→ℂ:=
  match a.2.1 with
  | none=>actualOldOnsiteSpinRow432 a.1 a.2.2
      (fun c=>star (reflectSpin (clifford μ))*curvatureSpin U a.1 c)
  | some ρ=>actualOldOnsiteSpinRow432 a.1 a.2.2
      (fun c=>star (reflectSpin (clifford μ))*
        (((actualOldMirrorAxisSign432 μ ρ:ℝ):ℂ) • (curvatureSpin U a.1 c*gammaSpin ρ)))

def actualOldRawCurrentExchangedRead432 {n:ℕ}[NeZero n]{i j:Fin 4}(h:i≠j)
    (U:Config n)(a:ActualOldRawCurrentLabel432 n):Slot n→ℂ:=
  match a.2.1 with
  | none=>actualOldOnsiteSpinRow432 a.1 a.2.2
      (fun c=>star (reflectSpin (bisector h))*curvatureSpin U a.1 c)
  | some ρ=>actualOldOnsiteSpinRow432 a.1 a.2.2
      (fun c=>star (reflectSpin (bisector h))*(curvatureSpin U a.1 c*gammaSpin ρ))

def actualOldRawCurrentWordReflectedRequest432(r:ActualU1FiniteRegulator){k:ℕ}
    (μ:Fin 4)(a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j=>actualOldRawCurrentReflectedRead432 μ U (a j)

def actualOldRawCurrentWordExchangedRequest432(r:ActualU1FiniteRegulator){k:ℕ}{i j:Fin 4}(h:i≠j)
    (a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j=>actualOldRawCurrentExchangedRead432 h U (a j)

theorem actualOldSharpRawCurrentWordReflection432(r:ActualU1FiniteRegulator){k:ℕ}
    (μ:Fin 4)(a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n)(η:ℝ)(z:ℂ):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldRawCurrentWordReflectedRequest432 r μ a) η z=
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldRawCurrentWordRequest432 r (fun j=>(reverseSite μ (a j).1,(a j).2))) η z:=by
  apply actualOldSharpComplexPhysicalFunctionalMove432 r _ _ η z (reflection μ) rfl
  · intro U
    funext j i
    change actualOldRawCurrentReflectedRead432 μ (mirrored μ U) (a j) i=
      actualOldSourceRowsMove432 (reflection μ)
        (fun _ :Fin 1=>actualOldRawCurrentRead432 U (reverseSite μ (a j).1,(a j).2)) 0 i
    cases h:(a j).2.1
    · simp only [actualOldRawCurrentReflectedRead432,actualOldRawCurrentRead432,h]
      exact congrFun (actualOldTraceRowReflectPhysical432 U (a j).1 μ (a j).2.2).symm i
    · rename_i ρ
      simp only [actualOldRawCurrentReflectedRead432,actualOldRawCurrentRead432,h]
      exact congrFun (actualOldCurrentRowReflectPhysical432 U (a j).1 μ ρ (a j).2.2).symm i
  · exact fun U=>actualOldNativeMirrorCount432 η U μ

theorem actualOldSharpRawCurrentWordExchange432(r:ActualU1FiniteRegulator){k:ℕ}{i j:Fin 4}(h:i≠j)
    (a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n)(η:ℝ)(z:ℂ):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldRawCurrentWordExchangedRequest432 r h a) η z=
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldRawCurrentWordRequest432 r (fun t=>(relabel (Equiv.swap i j) (a t).1,
        (a t).2.1.map (Equiv.swap i j),(a t).2.2))) η z:=by
  apply actualOldSharpComplexPhysicalFunctionalMove432 r _ _ η z (exchangeAxes h) rfl
  · intro U
    funext t b
    change actualOldRawCurrentExchangedRead432 h (renameLinks (Equiv.swap i j) U) (a t) b=
      actualOldSourceRowsMove432 (exchangeAxes h)
        (fun _ :Fin 1=>actualOldRawCurrentRead432 U (relabel (Equiv.swap i j) (a t).1,
          (a t).2.1.map (Equiv.swap i j),(a t).2.2)) 0 b
    cases ht:(a t).2.1
    · simp only [actualOldRawCurrentExchangedRead432,actualOldRawCurrentRead432,ht,Option.map_none]
      exact congrFun (actualOldTraceRowExchangePhysical432 U (a t).1 h (a t).2.2).symm b
    · rename_i ρ
      simp only [actualOldRawCurrentExchangedRead432,actualOldRawCurrentRead432,ht,Option.map_some]
      exact congrFun (actualOldCurrentRowExchangePhysical432 U (a t).1 h ρ (a t).2.2).symm b
  · exact fun U=>actualOldNativeRenameCount432 η U (Equiv.swap i j)

end
end XuGap
