import ActualPortConstantPairPhaseCore432
import YM.CF.Paige.Grasp
import YM.CF.Brace.Palla
/-! Actual SU(2) port `Grasp.cost` and averaged reference song vanish on
admitted fields: every local original phase increment is identically
diagonal because the original port's pairing is constant. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

variable {N r b:Side}{j l n c:ℕ}{e p d a w:ℝ}
theorem actualPortTreadZero432(H:CoinG j l c n d a w)(G:Guide b e p d)
    (M:Tulip.Male)(hx:Bars r b N)(hc:c≤N.val)
    (U:Bkg (More N))(hU:Guard U e)(X Y:Stun N)
    (hX:Slow U (hook X) p)(hY:Slow U (hook Y) p):
    tread r b j l n M N hx U X Y=0:=by
  unfold Bars at hx
  subst N
  rw [tread_at]
  exact actualPortLickZero432 H G hc M U hU X Y hX hY

variable {B m L:Side}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{P:Grasp Y B e}
theorem actualPortGraspCostZero432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (M:Tulip.Male)(U:Skin m B)(hU:Guard U e)(X Z:Sheen m B)
    (hX:Slow U (hook X) P.p)(hZ:Slow U (hook Z) P.p):
    P.cost m M U X Z=0:=by
  unfold Grasp.cost
  exact actualPortTreadZero432 P.sprawls P.guardV M _ (P.clock.trans k) U hU X Z hX hZ

theorem actualPortSongZero432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (M:Tulip.Male)(U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (hX:Slow U (hook X) P.p):
    song m B (P.cost m M) U X=0:=by
  unfold song
  have hh:herald m B (P.cost m M) U X=0:=by
    funext v
    unfold herald
    by_cases hv:law m B U v=0
    · simp [hv]
    · rw [actualPortGraspCostZero432 P k M U hU _ X
        (starK P.topB P.baseY.1 hU (law_rich m B U v hv)) hX,mul_zero]
      rfl
  rw [hh]
  simp

theorem actualPortChantConstantPair432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (M:Tulip.Male)(U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    chant m B j M (P.cost m M) U=sized (coneP j M U X):=by
  let Z:=starfish m B U (cue_from U).choose
  unfold chant rootsD
  rw [show song m B (P.cost m M) U (starfish m B U (cue_from U).choose)=0 from
    actualPortSongZero432 P k M U hU Z (starK P.topB P.baseY.1 hU (cue_from U).choose_spec),
    neg_zero,Complex.exp_zero,one_smul,actualPortConeConstant432 (CSide m B) U _ X j M]
end
end Paper
#print axioms Paper.actualPortTreadZero432
#print axioms Paper.actualPortGraspCostZero432
#print axioms Paper.actualPortSongZero432
#print axioms Paper.actualPortChantConstantPair432
