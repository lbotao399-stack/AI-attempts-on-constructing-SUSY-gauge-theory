import ActualPortRawFirstWilsonIntegrandAll432
import ActualPaperNativeRootedPureGauge432

/-! Same raw physical doubled gauge field: exact rooted scalar regular
and force launch together with the literal original Elys first-male
all-rank Gaussian, chosen target AP cut and fixed smooth plaquette
cutoff. Undivided finite integrand; no continuum-limit/normalization
or original-name Branch theorem is inferred. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortNativeRootedFullUnmarked432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)
    (hEq:∀p:Cell (Domain m B),SU.group.chord (faceValue U p)≠b.threshold)
    (d:Site (CSide m B)):
    let N:=CSide m B
    let M:=Domain m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let D:=(frame actualPortRealColorHom432 (links U) d).overlap
    let K:ℝ:=Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ))
    let w:ℝ:=Real.exp (-(Design.top SU.group c).inChannels c b β U)*
      Real.exp (∑X:ActualNativeStartupHub432 M,masked b.threshold X.val.2
        (actualPaperNativeRootedScalar432 c β X) U)*
      actualPaperNativeRootedFueled432 c b β r U
    (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
      (actualPortNativeGaugeField432 U):ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*D))=
      ((K:ℂ)*actualPortBerezinLight432 (actualPortGrassGaussian432 C))*
        ((w:ℂ)*star (inner ℂ (mateK N) (changeM P U firstM))) := by
  dsimp only
  rw [actualPaperNativeRootedPureGauge432 c b β r h hB hr ht U hEq]
  exact actualPortRawFirstWilsonIntegrandAll432 P k U hU X β
    (actualPaperSmoothRadiusCutoff432 r) d

end
end Paper
#print axioms Paper.actualPortNativeRootedFullUnmarked432
