import ActualOldOrderedWordMixedCongruence432
import ActualU01SharpNativePhysicalFaceTest432

/-! Original U1 actual all-AP finite source rows and exact
physical undivided fieldWord congruence. No inverse/Pf
division at singular configurations. Row transport is the
literal right product by star of genuine native basis,
not an assumed unchanged source. Source-only. -/
namespace XuGap
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
  ActualOldOrderedWordMixed432
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldSourceRowsMove432(g:Symmetry n){k:ℕ}(f:Fin k→Slot n→ℂ):
    Fin k→Slot n→ℂ:=fun j i=>
  sourceRightMul432 (fun j a=>f j ((slotOrder n).symm a))
    (orderedMatrix (star g.basis.V)) j (slotOrder n i)

theorem actualOldPhysicalMajoranaCongruence432(g:Symmetry n)(U:Config n)(m:ℝ):
    orderedMatrix (majoranaMatrix (g.move U) m)=
      (orderedMatrix (star g.basis.V))ᵀ *orderedMatrix (majoranaMatrix U m)*
        orderedMatrix (star g.basis.V):=by
  have e:=massive_move g.basis (g.wilson U) m
  have h:=g.compatible
  unfold PreservesCharge at h
  rw [majoranaMatrix,←e,g.basis.actOp,majoranaMatrix,
    ←ordered_transpose,←ordered_mul,←ordered_mul,←mul_assoc (star g.basis.V)ᵀ charge,h]
  congr 1
  simp only [Matrix.mul_assoc]

theorem actualOldFieldWordMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    (U:r.gaugeConfig)(m:ℝ)(k:ℕ)(f:Fin k→Slot r.geometry.n→ℂ):
    fieldWord (g.move U) m k (actualOldSourceRowsMove432 g f)=fieldWord U m k f:=by
  unfold fieldWord
  rw [actualOldPhysicalMajoranaCongruence432 g U m]
  have hf:(fun j i=>actualOldSourceRowsMove432 g f j ((slotOrder r.geometry.n).symm i))=
      sourceRightMul432 (fun j a=>f j ((slotOrder r.geometry.n).symm a))
        (orderedMatrix (star g.basis.V)):=by
    funext j i
    simp [actualOldSourceRowsMove432]
  rw [hf,actualOrderedWordCongruence432,orientation_one r.geometry g.compatible,one_mul]

theorem actualOldSharpOriginalSourceMove432(r:ActualU1FiniteRegulator)
    (q q':ActualU1FiniteSourceRequest r)(η z:ℝ)(g:Symmetry r.geometry.n)
    (hdeg:q'.degree=q.degree)
    (hRows:∀U:r.gaugeConfig,
      (fun j:Fin q.degree=>q'.rows (g.move U) (Fin.cast hdeg.symm j))=
        actualOldSourceRowsMove432 g (q.rows U))
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualU01SharpCutoffNumerator432 r q' η z=actualU01SharpCutoffNumerator432 r q η z:=by
  unfold actualU01SharpCutoffNumerator432
  rw [←g.law (fun U=>(gaugeDensity r.beta U:ℂ)*
    fieldWord U masslessTuning q'.degree (q'.rows U)*(actualOldSharpWeight432 η z U:ℂ))]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [g.density,actualOldSharpWeightFailedCount432,actualOldSharpWeightFailedCount432]
  have hc:=congrArg Fin.val (hCount U)
  change (actualOldStartupFailed432 η (g.move U)).card=
    (actualOldStartupFailed432 η U).card at hc
  rw [hc]
  have hw:fieldWord (g.move U) masslessTuning q'.degree (q'.rows (g.move U))=
      fieldWord U masslessTuning q.degree (q.rows U):=by
    cases hdeg
    simpa only [Fin.cast_eq_self] using
      (congrArg (fieldWord (g.move U) masslessTuning q.degree) (hRows U)).trans
       (actualOldFieldWordMove432 r g U masslessTuning q.degree (q.rows U))
  rw [hw]

end
end XuGap
