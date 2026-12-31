import ActualOldNativeSharpGeneratorCount432

/-! Literal original local physical gauge-energy functional
covariance for actual all-AP reflection and axis exchange,
at every complex marker value in numerator/denominator
algebra. Real-positive normalization separately proved.
No nonphysical replacement of the vacuum/marker. Source-only. -/
noncomputable section
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualNativeCollarCompensatedStartup SeaTranslations
open scoped Matrix Matrix.L2OpNorm BigOperators

theorem actualOldNativeFaceChordSq432 {n:ℕ}[NeZero n](U:Config n)(x:Site n)(i j:Fin 4):
    actualOldNativeFaceChord432 U x i j ^ 2=‖plaquette U x i j-1‖^2:=by
  have he:=actualOldFundChordSquared432 (actualOldPlaquetteGroup432 U (x,i,j))
  rw [actualOldPlaquetteGroupRead432] at he
  unfold actualOldNativeFaceChord432
  rw [←he,Real.sq_sqrt (by positivity)]

theorem actualU01SharpLocalGaugeEnergyMove432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(g:Symmetry r.geometry.n)
    (p q:OldPlaquetteIndex r.geometry.n)
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U)
    (hChord:∀U:r.gaugeConfig,actualOldNativeFaceChord432 (g.move U) p.1 p.2.1 p.2.2=
      actualOldNativeFaceChord432 U q.1 q.2.1 q.2.2):
    actualU01SharpLocalGaugeEnergyFunctional432 r p η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r q η z:=by
  unfold actualU01SharpLocalGaugeEnergyFunctional432
  congr 1
  unfold actualOldSharpComplexIntegral432
  rw [←g.law (fun U=>actualU01SharpLocalGaugeEnergyDensity432 r p U*
    z^(actualOldSharpCount432 η U).val)]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [hCount,actualU01SharpLocalGaugeEnergyPhysical432,
    actualU01SharpLocalGaugeEnergyPhysical432,actualU01SharpVacuumDensityMove432]
  rw [←actualOldNativeFaceChordSq432,←actualOldNativeFaceChordSq432,hChord]

theorem actualU01SharpLocalGaugeEnergyMirror432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(μ i j:Fin 4)(h:i≠j)(x:Site r.geometry.n):
    actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r
        ((if i=μ∨j=μ then flipEnd μ x else reverseSite μ x),i,j) η z:=by
  apply actualU01SharpLocalGaugeEnergyMove432 r η z (reflection μ)
  · exact fun U=>actualOldNativeMirrorCount432 η U μ
  · intro U
    change actualOldNativeFaceChord432 (mirrored μ U) x i j=
      actualOldNativeFaceChord432 U (if i=μ∨j=μ then flipEnd μ x else reverseSite μ x) i j
    by_cases hi:i=μ
    · subst i
      simp only [true_or,if_true]
      exact actualOldNativeFaceChordMirrorAlong432 U h.symm x
    by_cases hj:j=μ
    · subst j
      simp only [hj,or_true,if_true]
      rw [actualOldNativeFaceChordSwap432 (mirrored μ U) x i μ,
        actualOldNativeFaceChordSwap432 U (flipEnd μ x) i μ]
      exact actualOldNativeFaceChordMirrorAlong432 U hi x
    simp only [hi,hj,or_self,if_false]
    exact actualOldNativeFaceChordMirrorTransverse432 U hi hj x

theorem actualU01SharpLocalGaugeEnergyExchange432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ){a b:Fin 4}(h:a≠b)
    (x:Site r.geometry.n)(i j:Fin 4):
    let p:=Equiv.swap a b
    actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r (relabel p x,p i,p j) η z:=by
  dsimp only
  apply actualU01SharpLocalGaugeEnergyMove432 r η z (exchangeAxes h)
  · exact fun U=>actualOldNativeRenameCount432 η U (Equiv.swap a b)
  · exact fun U=>actualOldNativeFaceChordRename432 U (Equiv.swap a b) x i j

end XuGap
