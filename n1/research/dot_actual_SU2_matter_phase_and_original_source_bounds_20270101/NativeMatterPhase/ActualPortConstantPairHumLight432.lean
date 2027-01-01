import ActualPortConstantPairCost432
import YM.CF.Spire.Pianos
/-! Exact source-body light rebind of original Spire.Sum hum/candle and
Spire.Elys changeM, before the heavy original module is coimportable.
The source functions are identical to the original bodies, names changed
only. `actualPortChangeMConstantPair432` pays literal original Guard and
proper actual period. It does not choose arbitrary phase. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Scroll YM.CF.Spire Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

def actualPortHumLight432(m B:Side)(F:Duet m B)(U:Skin m B)(X:Stun (CSide m B)):ℂ:=
  (Fintype.card (Sweep (CSide m B)):ℂ)⁻¹ * ∑ i:Sweep (CSide m B), payZ i (song m B F (flashA i U) (fireA i X))

def actualPortCandleLight432(m B:Side)(F:Duet m B)(x:Skin m B):ℂ:=
  let X:=starfish m B x (cue_from x).choose
  Complex.I * (actualPortHumLight432 m B F x X-song m B F x X).im

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

def actualPortChangeMLight432(P:Grasp Y B e)(U:Skin m B)(M:Tulip.Male):Wave (Single (CSide m B)):=
  Complex.exp (-actualPortCandleLight432 m B (P.cost m M) U) • chant m B j M (P.cost m M) U

theorem actualPortHumZero432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (M:Tulip.Male)(U:Skin m B)(hU:Guard U e)(X:Sheen m B)(hX:Slow U (hook X) P.p):
    actualPortHumLight432 m B (P.cost m M) U X=0:=by
  unfold actualPortHumLight432
  rw [Finset.sum_eq_zero,mul_zero]
  intro i hi
  rw [actualPortSongZero432 P k M (flashA i U) (keepC (xtra i.charge) (castX i) _ e hU)
    (fireA i X) (swayX (xtra i.charge) (castX i) U X P.p hX)]
  unfold payZ cSignX
  cases wageZ i <;> simp

theorem actualPortCandleZero432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (M:Tulip.Male)(U:Skin m B)(hU:Guard U e):actualPortCandleLight432 m B (P.cost m M) U=0:=by
  let X:=starfish m B U (cue_from U).choose
  have hX:Slow U (hook X) P.p:=starK P.topB P.baseY.1 hU (cue_from U).choose_spec
  change Complex.I * ((actualPortHumLight432 m B (P.cost m M) U X-song m B (P.cost m M) U X).im:ℂ)=0
  rw [actualPortHumZero432 P k M U hU X hX,actualPortSongZero432 P k M U hU X hX,sub_self]
  simp

theorem actualPortChangeMConstantPair432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (M:Tulip.Male)(U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    actualPortChangeMLight432 P U M=sized (filled (spar j M U) (postC X)):=by
  unfold actualPortChangeMLight432
  rw [actualPortCandleZero432 P k M U hU,neg_zero,Complex.exp_zero,one_smul,actualPortChantConstantPair432 P k M U hU X]
  rfl
end
end Paper
#print axioms Paper.actualPortHumZero432
#print axioms Paper.actualPortCandleZero432
#print axioms Paper.actualPortChangeMConstantPair432
