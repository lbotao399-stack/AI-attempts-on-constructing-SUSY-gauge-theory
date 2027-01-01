import ActualPortRootedMarkedNormalized432

/-! The normalized finite marked law uses exactly the same denominator
as the original actual unmarked law, including the AP seam sign for the
empty word. No new weighting convention. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortRawTargetMarkedEmpty432 (β r:ℝ)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortRawTargetMarkedIntegral432 β r d Z []=
      actualPortRawTargetUnmarkedIntegral432 β r d (fun _ : Skin m B=>1):=by
  unfold actualPortRawTargetMarkedIntegral432 actualPortRawTargetUnmarkedIntegral432
  simp [actualPortTargetWord432]

theorem actualPortOriginalPhysicalMarkedReaderEmpty432
    (P:Grasp Y B e)(X:Sheen m B)(U:Skin m B)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortOriginalPhysicalMarkedReader432 P X U Z []=
      star (inner ℂ (mateK (CSide m B)) (changeM P U firstM)):=by
  simp [actualPortOriginalPhysicalMarkedReader432,actualPortPhysicalToOriginalSigma432,
    actualPortPhysicalPreSigmaWord432]

theorem actualPortRootedMarkedEmpty432
    (P:Grasp Y B e)(X:Sheen m B)(c:Clip)(b:BudgetPoint)(β r:ℝ)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortRootedMarkedIntegral432 P X c b β r d Z []=
      actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1):=by
  unfold actualPortRootedMarkedIntegral432 actualPortRootedUnmarkedIntegral432
  simp [actualPortOriginalPhysicalMarkedReaderEmpty432]
end
end Paper
#print axioms Paper.actualPortRawTargetMarkedEmpty432
#print axioms Paper.actualPortOriginalPhysicalMarkedReaderEmpty432
#print axioms Paper.actualPortRootedMarkedEmpty432
