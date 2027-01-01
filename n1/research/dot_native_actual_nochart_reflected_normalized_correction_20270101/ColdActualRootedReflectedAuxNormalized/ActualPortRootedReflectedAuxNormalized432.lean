import ActualPortRootedReflectedAuxNumerator432
/-! Same reflected physical auxiliary pair and empty pair integrated
on the original raw gauge law. The one fixed fibre orientation and
original reference cancel before division; no interacting partition
nonzero assumption. This is exact finite totalized normalization. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortEmuDressedOriginalEmptyTest432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortEmuDressedEvaluatedTest432 X o t R ord d Z []=(1:YM.CF.Fixed.Test (CSide m B)):=by
  funext U
  simp [actualPortEmuDressedEvaluatedTest432,actualPortEmuDressedTestTerms432,actualPortEmuReaderTerms432,
    actualPortEmuPhysicalPreWholeTerms432,YM.CF.Emu.zoneA,YM.CF.Emu.train,rollC]

theorem actualPortOriginalReflectedEmptyPair432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 ([]:List (Site (CSide m B)×ActualPortFieldLight432)))
      (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z [])*
      actualPortEmuDressedEvaluatedTest432 X o t R ord d Z []=(1:YM.CF.Fixed.Test (CSide m B)):=by
  rw [actualPortEmuDressedOriginalEmptyTest432]
  funext U
  simp [YM.CF.Fixed.reflectTest,YM.CF.Reed.reverseW,actualPortPhysicalWordParity432,YM.CF.Reflect.chord,theta_one]

theorem actualPortOriginalNumeratorOne432(P:Grasp Y B e)(V:GramM (CSide m B))(T:Loom (CSide m B)):
    YM.CF.Fixed.numerator P V T (1:YM.CF.Fixed.Test (CSide m B))=partitionZ V P T:=by
  simp [YM.CF.Fixed.numerator,YM.CF.Fixed.functional,partitionZ,act_one]

theorem actualPortOriginalFixedMarkedReferenceNonzero432(X:Sheen m B):
    actualPortMarkedNativeFiber432 (Tset (CSide m B))ᶜ (postC X) (tickA (CSide m B)) []≠0:=by
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let C:=postC X
  have hcut:cutM sᶜ=tickA N:=by unfold s;rw [compl_compl,←touchP]
  change actualPortMarkedNativeFiber432 s C (tickA N) []≠0
  rw [←hcut]
  apply actualPortNativeMarkedReferenceNonzero432
  · exact starC (hook X ∘ node) (fun i=>hookN X (node i))
  · exact actualPortPostCReal432 N X
  · exact LxxX X
  · simpa only [s,compl_compl] using stoneQ X

theorem actualPortRootedReflectedAuxNormalized432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortRawReflectedAuxPairIntegral432 X o R β r i d Z w v /
      actualPortRawReflectedAuxPairIntegral432 X o R β r i d Z [] []=
        star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
          (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)*
            actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v)):=by
  obtain ⟨κ,hκ,h⟩:=actualPortRootedReflectedAuxNumerator432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  have hw:=h P hp X o t R hR0 ord c b β r k l hc hB hr hrk ht ht2 T hT hR i d Z hZ w v
  have he:=h P hp X o t R hR0 ord c b β r k l hc hB hr hrk ht ht2 T hT hR i d Z hZ [] []
  rw [actualPortOriginalReflectedEmptyPair432,actualPortOriginalNumeratorOne432] at he
  rw [←mul_div_mul_left _ _ hκ,hw,he,mul_div_mul_left _ _ (actualPortOriginalFixedMarkedReferenceNonzero432 X)]
  unfold YM.CF.Fixed.evalNormalized
  exact (star_div₀ _ _).symm
end
end Paper
#print axioms Paper.actualPortEmuDressedOriginalEmptyTest432
#print axioms Paper.actualPortOriginalReflectedEmptyPair432
#print axioms Paper.actualPortOriginalNumeratorOne432
#print axioms Paper.actualPortOriginalFixedMarkedReferenceNonzero432
#print axioms Paper.actualPortRootedReflectedAuxNormalized432
