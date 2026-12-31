import ActualU01SharpNativeLocalGaugeAllFaces432
import ActualU01SharpVacuumCountPositivePressure432

/-! Actual normalized single positive-face rare-event
observable using the SAME undivided old sharp count law.
No per-configuration division by vacuum, no new tilt.
Native finite covariance and positive count Jensen.
Source-only. -/
noncomputable section
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped BigOperators

def actualU01SharpFaceTestFunctional432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)
    (f:ℝ→ℂ)(p:OldPlaquetteIndex r.geometry.n):ℂ:=
  actualOldSharpComplexIntegral432 η
    (fun U=>actualU01SharpVacuumDensity432 r U*
      f (actualOldNativeFaceChord432 U p.1 p.2.1 p.2.2)) z/
    actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z

theorem actualU01SharpFaceTestMove432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(f:ℝ→ℂ)(g:Symmetry r.geometry.n)
    (p q:OldPlaquetteIndex r.geometry.n)
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U)
    (hChord:∀U:r.gaugeConfig,actualOldNativeFaceChord432 (g.move U) p.1 p.2.1 p.2.2=
      actualOldNativeFaceChord432 U q.1 q.2.1 q.2.2):
    actualU01SharpFaceTestFunctional432 r η z f p=
      actualU01SharpFaceTestFunctional432 r η z f q:=by
  unfold actualU01SharpFaceTestFunctional432
  congr 1
  unfold actualOldSharpComplexIntegral432
  rw [←g.law (fun U=>actualU01SharpVacuumDensity432 r U*
    f (actualOldNativeFaceChord432 U p.1 p.2.1 p.2.2)*z^(actualOldSharpCount432 η U).val)]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [hCount,hChord,actualU01SharpVacuumDensityMove432]

theorem actualU01SharpFaceTestSite432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(f:ℝ→ℂ)(i j:Fin 4)(x y:Site r.geometry.n):
    actualU01SharpFaceTestFunctional432 r η z f (x,i,j)=
      actualU01SharpFaceTestFunctional432 r η z f (y,i,j):=by
  apply on_torus (fun x=>actualU01SharpFaceTestFunctional432 r η z f (x,i,j)) _ x y
  intro x ν
  apply actualU01SharpFaceTestMove432 r η z f (translation ν)
  · exact fun U=>actualOldSharpTranslatedCount432 η ν U
  · intro U
    change actualOldNativeFaceChord432 (step ν U) x i j=
      actualOldNativeFaceChord432 U (advance x ν) i j
    unfold actualOldNativeFaceChord432
    rw [step_plaquette]

theorem actualU01SharpFaceTestSwapOrIdentity432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(f:ℝ→ℂ)(a b i j:Fin 4)(x:Site r.geometry.n):
    actualU01SharpFaceTestFunctional432 r η z f (x,i,j)=
      actualU01SharpFaceTestFunctional432 r η z f (x,Equiv.swap a b i,Equiv.swap a b j):=by
  by_cases h:a=b
  · subst b
    simp
  · have hm:=actualU01SharpFaceTestMove432 r η z f (exchangeAxes h)
      (x,i,j) (relabel (Equiv.swap a b) x,Equiv.swap a b i,Equiv.swap a b j)
      (fun U=>actualOldNativeRenameCount432 η U (Equiv.swap a b))
      (fun U=>actualOldNativeFaceChordRename432 U (Equiv.swap a b) x i j)
    exact hm.trans (actualU01SharpFaceTestSite432 r η z f _ _ _ x)

theorem actualU01SharpFaceTestAllFaces432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(f:ℝ→ℂ)(i j a b:Fin 4)
    (h:i≠j)(hab:a≠b)(x y:Site r.geometry.n):
    actualU01SharpFaceTestFunctional432 r η z f (x,i,j)=
      actualU01SharpFaceTestFunctional432 r η z f (y,a,b):=by
  let p:=Equiv.swap i a
  have hpa:p i=a:=Equiv.swap_apply_left i a
  have hpj:p j≠a:=by rw [←hpa]; exact p.injective.ne h.symm
  let q:=Equiv.swap (p j) b
  have hqj:q (p j)=b:=Equiv.swap_apply_left _ _
  have hqa:q a=a:=Equiv.swap_apply_of_ne_of_ne hpj.symm hab
  calc
    _=actualU01SharpFaceTestFunctional432 r η z f (x,p i,p j):=
      actualU01SharpFaceTestSwapOrIdentity432 r η z f i a i j x
    _=actualU01SharpFaceTestFunctional432 r η z f (x,q (p i),q (p j)):=
      actualU01SharpFaceTestSwapOrIdentity432 r η z f (p j) b (p i) (p j) x
    _=actualU01SharpFaceTestFunctional432 r η z f (x,a,b):=by rw [hpa,hqa,hqj]
    _=_:=actualU01SharpFaceTestSite432 r η z f a b x y

def actualU01SharpFailureFunctional432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(p:OldPlaquetteIndex r.geometry.n):ℂ:=
  if p.2.1<p.2.2 then actualU01SharpFaceTestFunctional432 r η z
    (fun c=>if η<c then 1 else 0) p else 0

theorem actualU01SharpFailureAllPositiveFaces432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(p q:OldPlaquetteIndex r.geometry.n)
    (hp:p.2.1<p.2.2)(hq:q.2.1<q.2.2):
    actualU01SharpFailureFunctional432 r η z p=
      actualU01SharpFailureFunctional432 r η z q:=by
  simp only [actualU01SharpFailureFunctional432,hp,hq,if_true]
  exact actualU01SharpFaceTestAllFaces432 r η z _ _ _ _ _ hp.ne hq.ne _ _

end XuGap
