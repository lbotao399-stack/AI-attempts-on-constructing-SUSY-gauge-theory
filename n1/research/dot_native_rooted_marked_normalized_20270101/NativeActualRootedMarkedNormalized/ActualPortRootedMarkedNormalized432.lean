import ActualPortOriginalMarkedOrdinaryTarget432
import ActualPortOriginalMarkedReferenceNonzero432
import ActualPortOriginalChargeIndependent432
import ActualPortNativeRootedUnmarkedReference432

/-! Exact finite normalized marked law on the same raw physical doubled
gauge prior. The target field insertion is the literal physical word
with the same cutoff and AP cut; the native reader is the actual
original Elys source in Single coordinates. Global orientation and
face factors cancel, not per-configuration Pfaffians. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortOriginalPhysicalMarkedReader432(P:Grasp Y B e)(X:Sheen m B)
    (U:Skin m B)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  let N:=CSide m B
  let O:=actualPortPhysicalToOriginalSigma432 N
    (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w)
  star (inner ℂ (mateK N)
    (acts (cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
      (actualPortOriginalMarkedRightSupport432 X) O)) (changeM P U firstM)))

def actualPortRawTargetMarkedIntegral432(β r:ℝ)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  let N:=CSide m B
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫U:Skin m B,(actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
      (actualPortNativeGaugeField432 U):ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (C*(frame actualPortRealColorHom432 (links U) d).overlap)*
          actualPortTargetWord432 (actualPortNativeGaugeField432 U) Z w)
        ∂YM.Wilson.prior SU.group (Domain m B)

def actualPortRootedMarkedIntegral432(P:Grasp Y B e)(X:Sheen m B)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  ∫U:Skin m B,(actualPortNativeRootedGaugeWeight432 c b β r U:ℂ)*
    ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod *
      actualPortOriginalPhysicalMarkedReader432 P X U Z w)
      ∂YM.Wilson.prior SU.group (Domain m B)

theorem actualPortTargetMarkSeamSquare432(d:Site (CSide m B))
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    let S:=(w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod
    S*S=1:=by
  dsimp only
  induction w with
  | nil=>simp
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons]
    rw [mul_mul_mul_comm,ih,mul_one]
    unfold actualPortSeamFieldSign432
    split_ifs
    · exact actualPortSeamSiteSignSquare432 _ _
    · simp

theorem actualPortRootedMarkedIntegralCross432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e):
    let N:=CSide m B
    let M:=Domain m B
    let ref:=actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) []
    let W:ℂ:=(Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ)):ℂ)*ref
    ∃K:ℂ,K≠0 ∧ W≠0 ∧ ∀ (d:Site N)
      (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
      (w:List (Site N×ActualPortFieldLight432)),(w.map Prod.fst).Nodup→
      K*actualPortRawTargetMarkedIntegral432 β r d Z w=
        W*actualPortRootedMarkedIntegral432 P X c b β r d Z w:=by
  dsimp only
  let N:=CSide m B
  let M:=Domain m B
  let ref:=actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) []
  let W:ℂ:=(Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ)):ℂ)*ref
  obtain ⟨K,hK,hmark⟩:=actualPortOriginalMarkedOrdinaryTarget432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  have hRef:ref≠0:=by
    unfold ref
    have hB0:cutM (((Tset N)ᶜ)ᶜ)=tickA N:=by rw [compl_compl,←touchP]
    rw [←hB0]
    apply actualPortNativeMarkedReferenceNonzero432
    · exact starC (hook X ∘ node) (fun i=>hookN X (node i))
    · exact actualPortPostCReal432 N X
    · exact LxxX X
    · simpa only [compl_compl] using stoneQ X
  refine ⟨K,hK,mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hRef,?_⟩
  intro d Z hZ w hw
  unfold actualPortRawTargetMarkedIntegral432 actualPortRootedMarkedIntegral432
  dsimp only
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  have hn:1<M.val:=by
    change 1<N.val*2
    exact (show 1<2 by decide).trans_le (Nat.mul_le_mul_right 2 (Nat.one_le_of_lt N.property))
  filter_upwards [actualPortNativeRootedGaugeWeightAE432 hn c b β r h hB hr ht ht2] with U hU
  change actualPortNativeRootedGaugeWeight432 c b β r U=bare β U*∏p:Cell M,actualPaperNativeFaceCutoff432 r U p at hU
  by_cases hc:(∏p:Cell M,actualPaperNativeFaceCutoff432 r U p)=0
  · rw [hc,mul_zero] at hU
    rw [hU,Complex.ofReal_zero,zero_mul,mul_zero]
    rw [actualPortNativeWilsonWeight432]
    change K*((((Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ))*bare β U*
      (∏p:Cell M,actualPaperNativeFaceCutoff432 r U p)):ℝ):ℂ)*_)=0
    rw [hc,mul_zero,Complex.ofReal_zero,zero_mul,mul_zero]
  · have hg:=actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hc
    have he:=hmark P k U hg X d Z hZ w hw
    let S:ℂ:=(w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod
    have hS:S*S=1:=actualPortTargetMarkSeamSquare432 d w
    have hmark' : K * actualPortBerezinLight432
        (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432*
          (frame actualPortRealColorHom432 (links U) d).overlap)*
          actualPortTargetWord432 (actualPortNativeGaugeField432 U) Z w)=
        ref*(S*actualPortOriginalPhysicalMarkedReader432 P X U Z w):=by
      have hh:=congrArg (fun a:ℂ=>S*a) he
      change S*(K*(S*_))=S*(ref*actualPortOriginalPhysicalMarkedReader432 P X U Z w) at hh
      calc _=(S*S)*(K*_):=by rw [hS,one_mul]
           _=S*(K*(S*_)):=by ring
           _=_:=hh.trans (by ring)
    rw [actualPortNativeWilsonWeight432]
    change K * (((Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ))*bare β U*
      (∏p:Cell M,actualPaperNativeFaceCutoff432 r U p):ℝ):ℂ)*_)=
        W*((actualPortNativeRootedGaugeWeight432 c b β r U:ℂ)*(S*actualPortOriginalPhysicalMarkedReader432 P X U Z w))
    rw [hU]
    push_cast
    calc _=(Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ)):ℂ)*
      (bare β U:ℂ)*((∏p:Cell M,actualPaperNativeFaceCutoff432 r U p:ℝ):ℂ)*
        (K*actualPortBerezinLight432
          (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432*
            (frame actualPortRealColorHom432 (links U) d).overlap)*
            actualPortTargetWord432 (actualPortNativeGaugeField432 U) Z w)):=by push_cast;ring
      _=_:=by rw [hmark'];unfold W;push_cast;ring

theorem actualPortRootedMarkedNormalized432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup):
    actualPortRawTargetMarkedIntegral432 β r d Z w / actualPortRawTargetMarkedIntegral432 (B:=B) (m:=m) β r d Z []=
      actualPortRootedMarkedIntegral432 P X c b β r d Z w / actualPortRootedMarkedIntegral432 P X c b β r d Z []:=by
  obtain ⟨K,hK,hW,hcross⟩:=actualPortRootedMarkedIntegralCross432 P k X c b β r h hB hr ht ht2 hR
  have hn:=hcross d Z hZ w hw
  have hd:=hcross d Z hZ [] (by simp)
  rw [←mul_div_mul_left _ _ hK,hn,hd,mul_div_mul_left _ _ hW]

end
end Paper
#print axioms Paper.actualPortTargetMarkSeamSquare432
#print axioms Paper.actualPortRootedMarkedIntegralCross432
#print axioms Paper.actualPortRootedMarkedNormalized432
