import ActualPortRootedDressedOriginalRootedRatioFineRebind432
import ActualPortTargetCFCMarkedCorrelation432
/-! Exact finite CFC correlation on the original opposite AP cut, original
physical position a*valMinAbs, original test f and a^(4*k) weight. The
old normalized evaluated FC test contains the same U-dependent sources;
its scalar field normalization is the explicit inverse-spacing product.
No centered old cover or extra renormalization inside Z is inferred. -/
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

def actualPortOriginalOppositeCut432(N:Side):Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)

def actualPortPhysicalCorrelationScale432(a:ℝ){k:ℕ}(l:Fin k→ActualPortFieldLight432):ℂ:=
  (List.ofFn fun i=>actualPortEmuPhysicalScaleFactor432 a (l i)).prod

theorem actualPortPhysicalCorrelationWordScale432(a:ℝ){k:ℕ}(x:Fin k→Site (CSide m B))(l:Fin k→ActualPortFieldLight432):
    ((List.ofFn fun i=>(x i,l i)).map fun z=>actualPortEmuPhysicalScaleFactor432 a z.2).prod=
      actualPortPhysicalCorrelationScale432 a l:=by
  simp [actualPortPhysicalCorrelationScale432,List.map_ofFn,Function.comp_def]

def actualPortOriginalDressedEvaluatedCorrelation432(P:Grasp Y B e)(X:Sheen m B)(o:Site (CSide m B))(t:E)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(c:Clip)(b:BudgetPoint)
    (a β r:ℝ)(T:Loom (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ):ℂ:=
  ∑ x:Fin k→Site (CSide m B),(a:ℂ)^(4*k)*f (fun i=>actualPortPositionPrefix432 a (x i))*
    star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
      (actualPortEmuDressedEvaluatedTest432 X o t a⁻¹ ord (actualPortOriginalOppositeCut432 (CSide m B)) Z
        (List.ofFn fun i=>(x i,l i))))

theorem actualPortTargetCFCDressedOriginalCorrelation432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(a β r k0:ℝ)(l0:ℕ)(ha:0<a)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k0)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k0 e l0 T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ)
    (hf:∀ x:Fin k→Site (CSide m B),¬Function.Injective x→f (fun i=>actualPortPositionPrefix432 a (x i))=0):
    actualPortPhysicalCorrelationScale432 a l *
      actualPortTargetCFCMarkedCorrelation432 a β r (actualPortOriginalOppositeCut432 (CSide m B)) Z l f=
      actualPortOriginalDressedEvaluatedCorrelation432 P X o t ord c b a β r T Z l f:=by
  let d:=actualPortOriginalOppositeCut432 (CSide m B)
  rw [actualPortTargetCFCMarkedCorrelationTransport432 P hp X c b a β r hc hB hr ht ht2 hR d Z hZ l f hf]
  unfold actualPortRootedMarkedCorrelation432 actualPortOriginalDressedEvaluatedCorrelation432
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  let w:=List.ofFn (fun i=>(x i,l i))
  have he:=actualPortRootedDressedOriginalRootedRatio432 P hp X o t a ha ord c b β r k0 l0 hc hB hr hrk ht ht2 T hT hR d Z hZ w
  rw [actualPortPhysicalCorrelationWordScale432] at he
  change _ * (_ * _ * (actualPortRootedMarkedIntegral432 P X c b β r d Z w /
      actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1)))=
    _ * _ * star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
      (actualPortEmuDressedEvaluatedTest432 X o t a⁻¹ ord d Z w))
  rw [←he]
  ring
end
end Paper
#print axioms Paper.actualPortPhysicalCorrelationWordScale432
#print axioms Paper.actualPortTargetCFCDressedOriginalCorrelation432
