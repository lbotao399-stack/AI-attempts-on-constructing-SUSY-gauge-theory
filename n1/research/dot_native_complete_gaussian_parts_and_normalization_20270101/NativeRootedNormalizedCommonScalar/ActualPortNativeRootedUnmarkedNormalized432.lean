import ActualPortNativeRootedUnmarkedIntegral432

/-! Exact normalized unmarked finite law on the same doubled physical
gauge prior. Global fixed charge/face constants cancel once, never
configuration-wise. A target reference nonzero receipt is the only
extra scalar premise; no nonzero interacting partition is assumed. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

def actualPortRawTargetUnmarkedIntegral432
    [LinearOrder (Tx (CSide m B) (Fin 3))](β r:ℝ)(d:Site (CSide m B))(F:Skin m B→ℂ):ℂ:=
  let C:=spin (CSide m B) (Fin 3) actualPortTargetChargeLight432
  ∫U:Skin m B,(actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
      (actualPortNativeGaugeField432 U):ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (C*(frame actualPortRealColorHom432 (links U) d).overlap))*F U
        ∂YM.Wilson.prior SU.group (Domain m B)

def actualPortRootedUnmarkedIntegral432
    (P:Grasp Y B e)(c:Clip)(b:BudgetPoint)(β r:ℝ)(F:Skin m B→ℂ):ℂ:=
  ∫U:Skin m B,(actualPortNativeRootedGaugeWeight432 c b β r U:ℂ)*
    star (inner ℂ (mateK (CSide m B)) (changeM P U firstM))*F U
      ∂YM.Wilson.prior SU.group (Domain m B)

theorem actualPortRootedUnmarkedNormalized432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (hRef:actualPortBerezinLight432
      (actualPortGrassGaussian432 (spin (CSide m B) (Fin 3) actualPortTargetChargeLight432))≠0)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(F:Skin m B→ℂ):
    actualPortRawTargetUnmarkedIntegral432 β r d F /
      actualPortRawTargetUnmarkedIntegral432 β r d (fun _=>1)=
    actualPortRootedUnmarkedIntegral432 P c b β r F /
      actualPortRootedUnmarkedIntegral432 (m:=m) P c b β r (fun _=>1):=by
  unfold actualPortRawTargetUnmarkedIntegral432 actualPortRootedUnmarkedIntegral432
  dsimp only
  rw [actualPortNativeRootedUnmarkedIntegral432 P k X c b β r h hB hr ht ht2 hR d F,
    actualPortNativeRootedUnmarkedIntegral432 P k X c b β r h hB hr ht ht2 hR d (fun _=>1)]
  apply mul_div_mul_left
  apply mul_ne_zero
  · exact_mod_cast (Real.exp_pos _).ne'
  · exact hRef

end
end Paper
#print axioms Paper.actualPortRootedUnmarkedNormalized432
