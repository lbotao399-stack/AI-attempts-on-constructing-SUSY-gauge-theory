import ActualPortPhysicalReflectedPairSeparated432
/-! Exact ordinary physical target Berezin pair for the actual old
reflected local field word. The reflected field family is explicitly
signed-path and theta-transformed in the actual physical color basis,
with the precise charge contact for each local quadratic. Positive
separated site words pay original auxiliary no-cross-contact with one
whole Gaussian; no factorized expectations or continuum limit. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators InnerProductSpace Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalReflectedPhysicalOrdinary432:
    let N:=CSide m B
    ∃κ:ℂ,κ≠0 ∧ ∀ (P:Grasp Y B e)(k:P.roundZ≤N.val)(U:Skin m B)(hU:Guard U e)(X:Sheen m B)
      (o:Site N)(t:E)(R:ℝ)(hR:0≤R)(ord:Site N×ActualPortFieldLight432→Lattice.Order)
      (i:Axis)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
      (w v:List (Site N×ActualPortFieldLight432))
      (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
      (hpos:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<N.val),
      (κ*actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v) *
        actualPortBerezinLight432
          (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432 *
             (frame actualPortRealColorHom432 (links U) d).overlap) *
            ((actualPortPhysicalReflectedPairRoster432 X U i d Z w v).map
              fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod)=
      actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) [] *
        star (inner ℂ (mateK N)
          (acts (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U *
              actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v U) (changeM P U firstM))):=by
  dsimp only
  let N:=CSide m B
  obtain ⟨κ,hκ,hK⟩:=actualPortOriginalReflectedPhysicalPairCutFiber432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  obtain ⟨ρ,hρ,hRho⟩:=actualPortGeneralPhysicalOrdinarySeparated432 (N:=N)
  refine ⟨κ*ρ,mul_ne_zero hκ hρ,fun P k U hU X o t R hR ord i d Z hZ w v hw hv hpos=>?_⟩
  let S:=actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v
  let D:=actualPortPhysicalReflectedPairRoster432 X U i d Z w v
  let A:=spin N (Fin 3) actualPortTargetChargeLight432
  let B0:=A*(frame actualPortRealColorHom432 (links U) d).overlap
  have hd: (D.map Prod.fst).Nodup:=actualPortPhysicalReflectedPairSeparated432 X U i d Z w v hw hv hpos
  have hf:=hK P k U hU X o t R hR ord i d Z hZ w v
  rw [actualPortPhysicalReflectedPairRosterExact432 X o U R i d Z w v,map_smul,mul_smul_comm,map_smul,smul_eq_mul] at hf
  have he:=hRho B0 D hd
  have hker:actualPortAuxBlockKernel432 A B0=actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) B0:=rfl
  rw [hker,he] at hf
  rw [show (κ*ρ*actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v)*
    actualPortBerezinLight432 (actualPortGrassGaussian432 B0*((D.map fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod))=
      κ*(S*(ρ*actualPortBerezinLight432
          (actualPortGrassGaussian432 B0*((D.map fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod)))) from by unfold S;ring]
  exact hf
end
end Paper
#print axioms Paper.actualPortOriginalReflectedPhysicalOrdinary432
