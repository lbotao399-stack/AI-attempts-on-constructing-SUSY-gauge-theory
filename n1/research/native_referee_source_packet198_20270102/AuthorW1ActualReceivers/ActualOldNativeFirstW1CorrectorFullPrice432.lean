import ActualOldNativeFirstW1QuantitativeContourFourier432
import ActualOldNativeFirstW1CorrectorFullFromFourier432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeFirstW1CorrectorFullPrice432:
  ∃η K:ℝ,0<η ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)
       (Read:Type)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ),
        0≤a→a≤η/(2*(L:ℝ)^3)→
      ∀(x:ActualOldNativeSpinCompression432 n m)(c e:Fin 3),
      let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 X cut readF a
      (Summable (fun d:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d) ∧
        (∑'d:LiftVector,∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d)≤K*(L:ℝ)^14) ∧
      (Summable (fun d:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d) ∧
        (∑'d:LiftVector,∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d)≤K*(L:ℝ)^14):=by
  obtain ⟨η,K,hη,hK,hF⟩:=actualOldNativeFirstW1CorrectorFourierPrice432
  exact actualOldNativeFirstW1CorrectorFullPriceFromFourier432 η K hη hK hF

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorFullPrice432
