import ActualOldSharpNativePhysicalHopWord432

/-! Literal old multi-source gauge-dressed point rows: each
ordered source occurrence retains its own actual signed AP
hop word, no collapsing different paths before CAR. Exact
generator source transform by native basis on each row.
Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations
open scoped Matrix BigOperators

def actualOldHopWordSourceRequest432(r:ActualU1FiniteRegulator){k:ℕ}
    (s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432):
    ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j i=>actualOldPhysicalHopWord432 U (p j) (s j) i

def actualOldHopWordMovedRequest432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432):
    ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j i=>(star g.basis.V*actualOldPhysicalHopWord432 U (p j)) (s j) i

theorem actualOldHopWordSourceRowsMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432)
    (f:ActualOldPhysicalHopLetter432→ActualOldPhysicalHopLetter432)
    (h:∀(U:r.gaugeConfig) a,g.basis.actOp (actualOldPhysicalHop432 U a)=
      actualOldPhysicalHop432 (g.move U) (f a))(U:r.gaugeConfig):
    (actualOldHopWordMovedRequest432 r g s (fun j=>(p j).map f)).rows (g.move U)=
      actualOldSourceRowsMove432 g ((actualOldHopWordSourceRequest432 r s p).rows U):=by
  funext j i
  have he:=actualOldPhysicalHopWordMove432 g U f (h U) (p j)
  have hrow:star g.basis.V*actualOldPhysicalHopWord432 (g.move U) ((p j).map f)=
      actualOldPhysicalHopWord432 U (p j)*star g.basis.V:=by
    rw [←he]
    change star g.basis.V*(g.basis.V*actualOldPhysicalHopWord432 U (p j)*star g.basis.V)=_
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,g.basis.leftU,Matrix.one_mul]
  change (star g.basis.V*actualOldPhysicalHopWord432 (g.move U) ((p j).map f)) (s j) i=_
  rw [hrow,Matrix.mul_apply]
  unfold actualOldSourceRowsMove432 ActualOldOrderedWordMixed432.sourceRightMul432
  simp only [actualOldHopWordSourceRequest432,orderedMatrix,Equiv.symm_apply_apply]
  exact (Equiv.sum_comp (slotOrder r.geometry.n).symm
    (fun a=>actualOldPhysicalHopWord432 U (p j) (s j) a*(star g.basis.V) a i)).symm

theorem actualOldSharpHopWordSourceMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432)
    (f:ActualOldPhysicalHopLetter432→ActualOldPhysicalHopLetter432)
    (h:∀(U:r.gaugeConfig) a,g.basis.actOp (actualOldPhysicalHop432 U a)=
      actualOldPhysicalHop432 (g.move U) (f a))(η:ℝ)(z:ℂ)
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldHopWordMovedRequest432 r g s (fun j=>(p j).map f)) η z=
    actualOldSharpComplexPhysicalFunctional432 r (actualOldHopWordSourceRequest432 r s p) η z:=by
  apply actualOldSharpComplexPhysicalFunctionalMove432 r _ _ η z g rfl
  · intro U
    simpa using actualOldHopWordSourceRowsMove432 r g s p f h U
  · exact hCount

theorem actualOldSharpHopWordTranslation432(r:ActualU1FiniteRegulator)(ν:Fin 4)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432)
    (η:ℝ)(z:ℂ):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldHopWordMovedRequest432 r (translation ν) s p) η z=
    actualOldSharpComplexPhysicalFunctional432 r (actualOldHopWordSourceRequest432 r s p) η z:=by
  simpa using actualOldSharpHopWordSourceMove432 r (translation ν) s p id
    (fun U a=>actualOldPhysicalHopTranslate432 U ν a) η z (fun U=>actualOldSharpTranslatedCount432 η ν U)

theorem actualOldSharpHopWordReflection432(r:ActualU1FiniteRegulator)(μ:Fin 4)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432)
    (η:ℝ)(z:ℂ):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldHopWordMovedRequest432 r (reflection μ) s (fun j=>(p j).map (actualOldMirrorHopLetter432 μ))) η z=
    actualOldSharpComplexPhysicalFunctional432 r (actualOldHopWordSourceRequest432 r s p) η z:=
  actualOldSharpHopWordSourceMove432 r (reflection μ) s p _
    (fun U a=>actualOldPhysicalHopReflect432 U μ a) η z (fun U=>actualOldNativeMirrorCount432 η U μ)

theorem actualOldSharpHopWordExchange432(r:ActualU1FiniteRegulator){a b:Fin 4}(h:a≠b)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(p:Fin k→List ActualOldPhysicalHopLetter432)
    (η:ℝ)(z:ℂ):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldHopWordMovedRequest432 r (exchangeAxes h) s (fun j=>(p j).map (actualOldExchangeHopLetter432 a b))) η z=
    actualOldSharpComplexPhysicalFunctional432 r (actualOldHopWordSourceRequest432 r s p) η z:=
  actualOldSharpHopWordSourceMove432 r (exchangeAxes h) s p _
    (fun U t=>actualOldPhysicalHopExchange432 U h t) η z
    (fun U=>actualOldNativeRenameCount432 η U (Equiv.swap a b))

end
end XuGap
