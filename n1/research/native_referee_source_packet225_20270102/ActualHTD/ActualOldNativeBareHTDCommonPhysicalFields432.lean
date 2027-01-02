import ActualOldNativeBareFixedRadiusFieldJet432
import ActualOldNativeBareHTLineFullJet432
import ActualOldNativeBareCappedFullLineJet432
import ActualOldNativeDirectFrameJetCap432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "E" => (Link n×Fin 3→ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n)=>actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeFinOpPriceEntry432(A:Op n)(b:ℝ)(h:ActualOldNativeFiniteOpPrice432 A b)(i j:Slot n):
    ‖A i j‖≤b:=
  (Finset.single_le_sum (fun q (_:q∈Finset.univ)=>norm_nonneg (A i q)) (Finset.mem_univ j)).trans (h.1 i)

theorem actualOldNativeBareHTDCommonPhysicalFields432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t•u) else star (actualFrameExp (v+t•u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t•u) else star (actualFrameExp (v+t•u))) 0‖≤C)
    (hCap:∀w:E,‖w‖<R→∀cut:NativeSite n,∀k:ℕ,
      actualOldNativeBareCutCappedPower432 cut (Uexp w) k=(actualOldNativeBareCutSlack432 cut (Uexp w))^k)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)(k:ℕ):
    let K:=3*(4*(B+C+B^2))
    let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
    let M:=actualOldNativeBareHMass432
    let T:=actualOldNativeBareTMass432
    let t1:=2*M*D/256
    let t2:=(2*M*D+2*D^2)/256
    let Q:=1+T+t1+t2
    let d0:=8*actualOldNativeBareBlockRho432^k
    let d1:=(k:ℝ)*Q^k
    let d2:=(k:ℝ)^2*Q^k
    ∃(hH:0≤M)(hD:0≤D)(hT:0≤T)(ht1:0≤t1)(ht2:0≤t2)(hd0:0≤d0)(hd1:0≤d1)(hd2:0≤d2),
    (let A:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut (Uexp 0)) 1 rm 1 a
     let F:ActualNativePathField432 A E:=fun i j _ v c d=>actualOldNativeBareCutH432 cut (Uexp v) (i.1,i.2,c) (j.1,j.2,d)
     let P:=actualOldNativeBareFixedRadiusEnvelope432 (actualOldNativeBareCutH432 cut (Uexp 0)) 1 rm 1 a M D D hH hD hD
     ActualNativeCommonFieldJetBound432 A F P {v|‖v‖<R})∧
    (let A:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut (Uexp 0)) 2 rm 1 a
     let F:ActualNativePathField432 A E:=fun i j _ v c d=>actualOldNativeBareCutSlack432 cut (Uexp v) (i.1,i.2,c) (j.1,j.2,d)
     let P:=actualOldNativeBareFixedRadiusEnvelope432 (actualOldNativeBareCutSlack432 cut (Uexp 0)) 2 rm 1 a T t1 t2 hT ht1 ht2
     ActualNativeCommonFieldJetBound432 A F P {v|‖v‖<R})∧
    (let A:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut (Uexp 0) k) (2*k) rm 1 a
     let F:ActualNativePathField432 A E:=fun i j _ v c d=>actualOldNativeBareCutCappedPower432 cut (Uexp v) k (i.1,i.2,c) (j.1,j.2,d)
     let P:=actualOldNativeBareFixedRadiusEnvelope432 (actualOldNativeBareCutCappedPower432 cut (Uexp 0) k) (2*k) rm 1 a d0 d1 d2 hd0 hd1 hd2
     ActualNativeCommonFieldJetBound432 A F P {v|‖v‖<R}):=by
  dsimp only
  let K:=3*(4*(B+C+B^2))
  let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
  let M:=actualOldNativeBareHMass432
  let T:=actualOldNativeBareTMass432
  let t1:=2*M*D/256
  let t2:=(2*M*D+2*D^2)/256
  let Q:=1+T+t1+t2
  let d0:=8*actualOldNativeBareBlockRho432^k
  let d1:=(k:ℝ)*Q^k
  let d2:=(k:ℝ)^2*Q^k
  have hK:0≤K:=by dsimp [K];positivity
  have hG:=actualOldNativeBareGammaMassNonneg432
  have hGrad:=actualOldNativeSpinFiniteMassNonneg432 gradingSpin
  have hM:0≤M:=actualOldNativeBareHMassNonneg432
  have hD:0≤D:=by dsimp [D];positivity
  have hT:0≤T:=le_trans (by norm_num) actualOldNativeBareTMassOneLe432
  have ht1:0≤t1:=by dsimp [t1];positivity
  have ht2:0≤t2:=by dsimp [t2];positivity
  have hQ:0≤Q:=by dsimp [Q];positivity
  have hd0:0≤d0:=by dsimp [d0,actualOldNativeBareBlockRho432];positivity
  have hd1:0≤d1:=by dsimp [d1];positivity
  have hd2:0≤d2:=by dsimp [d2];positivity
  refine ⟨hM,hD,hT,ht1,ht2,hd0,hd1,hd2,?_,?_,?_⟩
  · apply actualOldNativeBareFixedRadiusFieldJet432 _ 1 rm 1 a M D D hM hD hD Uexp _
    · exact actualOldNativeDirectBareHSmooth432 cut
    · intro U x y h i j
      exact congrFun (congrFun ((actualOldNativeBareCutHRange432 cut).zero U x y h) i) j
    · intro v hv i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareCutHPrice432 cut (Uexp v)) i j
    · intro v hv u hu i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareHLineFullJet432 R B C hB hC hFrame v u (show ‖v‖<R from hv).le hu cut).first i j
    · intro v hv u hu i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareHLineFullJet432 R B C hB hC hFrame v u (show ‖v‖<R from hv).le hu cut).second i j
  · apply actualOldNativeBareFixedRadiusFieldJet432 _ 2 rm 1 a T t1 t2 hT ht1 ht2 Uexp _
    · exact actualOldNativeDirectBareTSmooth432 cut
    · intro U x y h i j
      exact congrFun (congrFun ((actualOldNativeBareCutSlackRange432 cut).zero U x y h) i) j
    · intro v hv i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareCutSlackPrice432 cut (Uexp v)) i j
    · intro v hv u hu i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareTLineFullJet432 R B C hB hC hFrame v u (show ‖v‖<R from hv).le hu cut).first i j
    · intro v hv u hu i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareTLineFullJet432 R B C hB hC hFrame v u (show ‖v‖<R from hv).le hu cut).second i j
  · apply actualOldNativeBareFixedRadiusFieldJet432 (fun U=>actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm 1 a d0 d1 d2 hd0 hd1 hd2 Uexp {v:E|‖v‖<R}
    · exact actualOldNativeDirectBareDSmooth432 cut k
    · exact fun U x y h i j=>actualOldNativeBareCappedPowerOutside432 cut U k x y h i j
    · intro v hv i j
      exact actualOldNativeBareCappedEntryPrice432 k ((actualOldNativeBareCutSlack432 cut (Uexp v))^k) i.1 j.1 i.2 j.2
    · intro v hv u hu i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareCappedFullLineJet432 R B C hB hC hFrame hCap v u (show ‖v‖<R from hv) hu cut k).first i j
    · intro v hv u hu i j
      exact actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareCappedFullLineJet432 R B C hB hC hFrame hCap v u (show ‖v‖<R from hv) hu cut k).second i j
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareHTDCommonPhysicalFields432
