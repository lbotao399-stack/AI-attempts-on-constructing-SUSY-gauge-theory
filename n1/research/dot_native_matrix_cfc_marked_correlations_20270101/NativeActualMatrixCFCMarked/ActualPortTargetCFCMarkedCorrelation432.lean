import ActualPortTargetMatrixCFCMarked432

/-! Actual target latticeCorrelation finite sum on the original
distinct-site test support, with the exact original position and
(a:ℂ)^(4*k) normalization. On coinciding arguments the test function is
zero; no statement about contact distributions in the continuum. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

abbrev ActualPortSpace432:=EuclideanSpace ℝ (Fin 4)
/-- The literal original Paper.Target.position in the same site coordinates. -/
def actualPortPositionPrefix432 {N:Side}(a:ℝ)(x:Site N):ActualPortSpace432:=
  WithLp.toLp 2 fun i=>a*((x i).valMinAbs:ℝ)

def actualPortTargetCFCMarkedCorrelation432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (a β r:ℝ)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ):ℂ:=
  ∑ x:Fin k→Site N,(a:ℂ)^(4*k)*f (fun i=>actualPortPositionPrefix432 a (x i))*
    (actualPortTargetCFCMarkedIntegral432 β r d Z (List.ofFn (fun i=>(x i,l i)))/
      actualPortTargetCFCMarkedIntegral432 β r d Z [])

def actualPortRootedMarkedCorrelation432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (P:Grasp Y B e)(X:Sheen m B)(c:Clip)(b:BudgetPoint)
    (a β r:ℝ)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ):ℂ:=
  ∑ x:Fin k→Site (CSide m B),(a:ℂ)^(4*k)*f (fun i=>actualPortPositionPrefix432 a (x i))*
    (actualPortRootedMarkedIntegral432 P X c b β r d Z (List.ofFn (fun i=>(x i,l i))) /
      actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1))

theorem actualPortTargetCFCMarkedCorrelationTransport432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (P:Grasp Y B e)(k0:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (c:Clip)(b:BudgetPoint)(a β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→ActualPortSpace432)→ℂ)
    (hf:∀ x:Fin k→Site (CSide m B),¬Function.Injective x→
      f (fun i=>actualPortPositionPrefix432 a (x i))=0):
    actualPortTargetCFCMarkedCorrelation432 a β r d Z l f =
      actualPortRootedMarkedCorrelation432 P X c b a β r d Z l f:=by
  unfold actualPortTargetCFCMarkedCorrelation432 actualPortRootedMarkedCorrelation432
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx:Function.Injective x
  · have hpair:(List.ofFn (fun i=>(x i,l i))).map Prod.fst=List.ofFn x:=by
      simp [List.map_ofFn,Function.comp_def]
    have hw:((List.ofFn (fun i=>(x i,l i))).map Prod.fst).Nodup:=by
      rw [hpair]
      exact List.nodup_ofFn.mpr hx
    rw [actualPortTargetCFCMarkedNormalized432 P k0 X c b β r h hB hr ht ht2 hR d Z hZ _ hw]
  · simp [hf x hx]

end
end Paper
#print axioms Paper.actualPortTargetCFCMarkedCorrelationTransport432
