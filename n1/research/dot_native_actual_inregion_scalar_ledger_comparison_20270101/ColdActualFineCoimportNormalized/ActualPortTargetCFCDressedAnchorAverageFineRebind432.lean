import ActualPortTargetCFCDressedOriginalCorrelationFineRebind432
/-! Exact whole weighted anchor-average and unscaled finite CFC
correlation on the same actual original source. The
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

theorem actualPortPhysicalCorrelationScaleNonzero432(a:ℝ)(ha:0<a){k:ℕ}(l:Fin k→ActualPortFieldLight432):
    actualPortPhysicalCorrelationScale432 a l≠0:=by
  unfold actualPortPhysicalCorrelationScale432
  apply List.prod_ne_zero
  intro hz
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hz
  have hn:actualPortEmuPhysicalScaleFactor432 a (l i)≠0:=by
    unfold actualPortEmuPhysicalScaleFactor432
    split
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (pow_pos (inv_pos.mpr ha) _)).ne'
    · exact pow_ne_zero _ (inv_ne_zero (by exact_mod_cast ha.ne'))
  exact hn hi

theorem actualPortTargetCFCDressedOriginalAnchorAverage432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(a β r k0:ℝ)(l0:ℕ)(ha:0<a)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k0)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k0 e l0 T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ)
    (hf:∀ x:Fin k→Site (CSide m B),¬Function.Injective x→f (fun i=>actualPortPositionPrefix432 a (x i))=0):
    actualPortPhysicalCorrelationScale432 a l *
      actualPortTargetCFCMarkedCorrelation432 a β r (actualPortOriginalOppositeCut432 (CSide m B)) Z l f=
      ∫t:E,actualPortOriginalDressedEvaluatedCorrelation432 P X o t ord c b a β r T Z l f ∂group.probHaar:=by
  rw [show (fun t:E=>actualPortOriginalDressedEvaluatedCorrelation432 P X o t ord c b a β r T Z l f)=
      (fun _ : E=>actualPortPhysicalCorrelationScale432 a l *
        actualPortTargetCFCMarkedCorrelation432 a β r (actualPortOriginalOppositeCut432 (CSide m B)) Z l f) from by
    funext t
    exact (actualPortTargetCFCDressedOriginalCorrelation432 P hp X o t ord c b a β r k0 l0 ha hc hB hr hrk ht ht2 T hT hR Z hZ l f hf).symm]
  simp [integral_const,probReal_univ]

theorem actualPortTargetCFCDressedOriginalUnscaled432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(a β r k0:ℝ)(l0:ℕ)(ha:0<a)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k0)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k0 e l0 T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ)
    (hf:∀ x:Fin k→Site (CSide m B),¬Function.Injective x→f (fun i=>actualPortPositionPrefix432 a (x i))=0):
    actualPortTargetCFCMarkedCorrelation432 a β r (actualPortOriginalOppositeCut432 (CSide m B)) Z l f=
      (actualPortPhysicalCorrelationScale432 a l)⁻¹ *
        actualPortOriginalDressedEvaluatedCorrelation432 P X o t ord c b a β r T Z l f:=by
  have hs:=actualPortTargetCFCDressedOriginalCorrelation432 P hp X o t ord c b a β r k0 l0 ha hc hB hr hrk ht ht2 T hT hR Z hZ l f hf
  have hn:=actualPortPhysicalCorrelationScaleNonzero432 a ha l
  apply mul_left_cancel₀ hn
  rw [hs,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

end
end Paper
#print axioms Paper.actualPortPhysicalCorrelationScaleNonzero432
#print axioms Paper.actualPortTargetCFCDressedOriginalAnchorAverage432
#print axioms Paper.actualPortTargetCFCDressedOriginalUnscaled432
