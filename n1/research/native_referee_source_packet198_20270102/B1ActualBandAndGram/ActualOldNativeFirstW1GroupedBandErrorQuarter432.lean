import ActualOldNativeBandErrorChooseSmall432
import ActualOldNativeFirstW1BandFourierUniform432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false

theorem actualOldNativeFirstW1GroupedBandErrorQuarter432:
    ∃w C:ℝ,0<w∧0<C∧
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a K:ℝ,0≤a→0<K→2*a*L≤w/2→
      ∃η:ℝ,0<η∧
        ∀{n:ℕ}[NeZero n]{Read:Type}(U:Config n)(cut:NativeSite n)(rm:Link n→List Read),
        let E:=actualOldNativeBandError432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
          U cut η K rm L a
        (∀i:ActualOldNativeSpinSite432 n,∀c:Fin 3,
          (∑'p:ActualOldNativeTwoBandPaths432×Fin 4,
            ENNReal.ofReal (∑j:ActualOldNativeSpinSite432 n,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖))≤1/4)∧
        (∀j:ActualOldNativeSpinSite432 n,∀d:Fin 3,
          (∑'p:ActualOldNativeTwoBandPaths432×Fin 4,
            ENNReal.ofReal (∑i:ActualOldNativeSpinSite432 n,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖))≤1/4):=by
  obtain ⟨w,C,hw,hC,hF⟩:=actualOldNativeFirstW1BandFourierUniform432
  refine ⟨w,C,hw,hC,?_⟩
  intro L hL ho h3 a K ha hK hsp
  exact actualOldNativeBandErrorChooseSmall432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
    L a w C K hC.le hw ha hK hsp (fun z s t=>(hF L hL ho h3 z s t).2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1GroupedBandErrorQuarter432
