import ActualPortNativeRootedFullUnmarked432
import ActualPaperNativeGuardRadius432
import ActualPaperHardCutoffBoundaryLight432
import ActualPortWilsonNormalizedIntegralLight432

/-! The literal same physical raw doubled gauge integral. The cutoff
support entails the original native Guard by the fixed radius theorem;
outside it both weighted integrands vanish. The threshold face boundary
has prior measure zero. Arbitrary bosonic multiplier is kept pointwise
on exactly the same raw field. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

def actualPortNativeRootedGaugeWeight432 {n:Side}(c:Clip)(b:BudgetPoint)(β r:ℝ)
    (U:Config SU.group n):ℝ:=
    Real.exp (-(Design.top SU.group c).inChannels c b β U)*
    Real.exp (∑X:ActualNativeStartupHub432 n,masked b.threshold X.val.2
      (actualPaperNativeRootedScalar432 c β X) U)*
    actualPaperNativeRootedFueled432 c b β r U

theorem actualPortNativeRootedGaugeWeightAE432 {n:Side}(hn:1<n.val)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2):
    ∀ᵐ U:Config SU.group n ∂YM.Wilson.prior SU.group n,
      actualPortNativeRootedGaugeWeight432 c b β r U=
      bare β U*∏p:Cell n,actualPaperNativeFaceCutoff432 r U p :=by
  have hface(p:Cell n):∀ᵐ U:Config SU.group n ∂YM.Wilson.prior SU.group n,
      SU.group.chord (faceValue U p)≠b.threshold:=by
    rw [ae_iff]
    simpa using actualPaperFaceChordBoundaryNull432 hn p b.threshold ht2
  filter_upwards [ae_all_iff.mpr hface] with U hU
  exact actualPaperNativeRootedPureGauge432 c b β r h hB hr ht U hU

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortNativeGuardFromNonzeroCutoff432 (r:ℝ)(hr:0<r)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (U:Skin m B)
    (hcut:(∏p:Cell (Domain m B),actualPaperNativeFaceCutoff432 r U p)≠0):
    Guard U e:=by
  apply hR (Domain m B) U
  intro p
  apply actualPaperSmoothRadiusNativeSupport432 hr (faceValue U p)
  intro hz
  apply hcut
  exact Finset.prod_eq_zero (Finset.mem_univ p) hz

theorem actualPortNativeRootedUnmarkedAE432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B)):
    let N:=CSide m B
    let M:=Domain m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let K:ℝ:=Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ))
    ∀ᵐ U:Skin m B ∂YM.Wilson.prior SU.group M,
      (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
        (actualPortNativeGaugeField432 U):ℂ)*
        actualPortBerezinLight432 (actualPortGrassGaussian432
          (C*(frame actualPortRealColorHom432 (links U) d).overlap))=
        ((K:ℂ)*actualPortBerezinLight432 (actualPortGrassGaussian432 C))*
          ((actualPortNativeRootedGaugeWeight432 c b β r U:ℂ)*
            star (inner ℂ (mateK N) (changeM P U firstM))) :=by
  dsimp only
  have hn:1<(Domain m B).val:=by
    change 1<(CSide m B).val*2
    refine (show 1<2 by decide).trans_le ?_
    exact Nat.mul_le_mul_right 2 (Nat.one_le_of_lt (CSide m B).property)
  have hface(p:Cell (Domain m B)):∀ᵐ U:Skin m B ∂YM.Wilson.prior SU.group (Domain m B),
      SU.group.chord (faceValue U p)≠b.threshold:=by
    rw [ae_iff]
    simpa using actualPaperFaceChordBoundaryNull432 hn p b.threshold ht2
  filter_upwards [ae_all_iff.mpr hface] with U hEq
  by_cases hc:(∏p:Cell (Domain m B),actualPaperNativeFaceCutoff432 r U p)=0
  · have hw:=actualPaperNativeRootedPureGauge432 c b β r h hB hr ht U hEq
    change actualPortNativeRootedGaugeWeight432 c b β r U= _ at hw
    rw [hc,mul_zero] at hw
    rw [hw,Complex.ofReal_zero,zero_mul,mul_zero,actualPortNativeWilsonWeight432]
    change (((Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod (Domain m B).val)):ℝ))*
      bare β U*(∏p:Cell (Domain m B),actualPaperNativeFaceCutoff432 r U p)):ℝ):ℂ)*_=0
    rw [hc,mul_zero,Complex.ofReal_zero,zero_mul]
  · exact actualPortNativeRootedFullUnmarked432 P k U
      (actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hc) X c b β r h hB hr ht hEq d

theorem actualPortNativeRootedUnmarkedIntegral432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(F:Skin m B→ℂ):
    let N:=CSide m B
    let M:=Domain m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let K:ℝ:=Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ))
    (∫U:Skin m B,(actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
      (actualPortNativeGaugeField432 U):ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (C*(frame actualPortRealColorHom432 (links U) d).overlap))*F U
      ∂YM.Wilson.prior SU.group M)=
      ((K:ℂ)*actualPortBerezinLight432 (actualPortGrassGaussian432 C))*
        ∫U:Skin m B,(actualPortNativeRootedGaugeWeight432 c b β r U:ℂ)*
          star (inner ℂ (mateK N) (changeM P U firstM))*F U
          ∂YM.Wilson.prior SU.group M :=by
  dsimp only
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actualPortNativeRootedUnmarkedAE432 P k X c b β r h hB hr ht ht2 hR d] with U hU
  rw [hU,mul_assoc]

end
end Paper
#print axioms Paper.actualPortNativeRootedGaugeWeightAE432
#print axioms Paper.actualPortNativeGuardFromNonzeroCutoff432
#print axioms Paper.actualPortNativeRootedUnmarkedAE432
#print axioms Paper.actualPortNativeRootedUnmarkedIntegral432
