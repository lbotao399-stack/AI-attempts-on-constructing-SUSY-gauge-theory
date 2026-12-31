import SeaTranslations.Translation
import SeaTranslations.MirrorWilson
import SeaTranslations.SwapWilson
import ActualU01SharpLocalGaugeEnergyMarker432

/-! Actual U1 finite unmarked vacuum symmetry on the SAME
closed physical regulator, using existing native full Wilson
basis/change-charge/Pfaffian proof. Translation, mirror and
axis exchange on the literal all-AP links, including all
zero configurations. Marker/observable transport separate. -/
noncomputable section
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  SeaTranslations ActualNativeCollarCompensatedStartup
open scoped BigOperators

theorem actualU01SharpVacuumDensityMove432
    (r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)(U:r.gaugeConfig):
    actualU01SharpVacuumDensity432 r (g.move U)=actualU01SharpVacuumDensity432 r U:=by
  unfold actualU01SharpVacuumDensity432
  rw [g.density,vacuum_move r.geometry g.compatible (massive_move _ (g.wilson U) _)]

theorem actualOldSharpTranslatedCount432 {n:ℕ}[NeZero n]
    (η:ℝ)(ν:Fin 4)(U:Config n):
    actualOldSharpCount432 η (step ν U)=actualOldSharpCount432 η U:=by
  classical
  apply Fin.ext
  change (actualOldStartupFailed432 η (step ν U)).card=
    (actualOldStartupFailed432 η U).card
  let e:Equiv.Perm (OldPlaquetteIndex n):=
    Equiv.prodCongr (advancePerm ν) (Equiv.refl (Fin 4×Fin 4))
  have h:(actualOldStartupFailed432 η (step ν U)).map e.toEmbedding=
      actualOldStartupFailed432 η U:=by
    ext p
    obtain ⟨q,rfl⟩:=e.surjective p
    simp [actualOldStartupFailed432,e,step_plaquette]
  rw [←h,Finset.card_map]

theorem actualU01SharpObservableTranslated432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(ν:Fin 4)
    (p:OldPlaquetteIndex r.geometry.n):
    actualU01SharpLocalGaugeEnergyFunctional432 r p η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r (advance p.1 ν,p.2) η z:=by
  unfold actualU01SharpLocalGaugeEnergyFunctional432
  congr 1
  unfold actualOldSharpComplexIntegral432
  rw [←step_integral ν (fun U=>actualU01SharpLocalGaugeEnergyDensity432 r p U*
    z^(actualOldSharpCount432 η U).val)]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [actualOldSharpTranslatedCount432]
  rw [actualU01SharpLocalGaugeEnergyPhysical432,actualU01SharpLocalGaugeEnergyPhysical432]
  rw [step_plaquette]
  have h:=actualU01SharpVacuumDensityMove432 r (translation ν) U
  simpa [translation] using congrArg (fun a:ℂ=>a*
    (‖plaquette U (advance p.1 ν) p.2.1 p.2.2-1‖^2:ℝ)*
    z^(actualOldSharpCount432 η U).val) h

end XuGap
