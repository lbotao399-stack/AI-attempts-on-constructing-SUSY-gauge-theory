import XuGap.SpinTurn

/-!
# Cutting the adjoint pair in the two Lorentz frames
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {u v : WeylPair} {g : L} {E j : ℝ} {e : GapScale} {D Y : ℝ → H →L[ℂ] H} {w : ℂ}

theorem ContinuumSector.transform_between (X : ContinuumSector S L ι)
    (g : L) {b c : ℝ} {x : H} (hb : 0 < b) (hc : 0 < c) (hx : S.cut b x = x)
    (wx : S.cut c ((X.action.motion g).W x) = (X.action.motion g).W x) :
    X.energy.core hc.le ((X.action.motion g).W x) =
      X.action.transform g (X.energy.core hb.le x) := by
  apply Subtype.ext
  change S.cut c _ = (X.action.motion g).W (S.cut b x)
  rw [hx,wx]

theorem SpinTurn.left (h : SpinTurn X g E u v) :
    BandTurn X.action g (boostFactor E (1/2))
      (fun d => X.spinBandQ d u) (fun d => X.spinBandQ d v) where
  source := (X.spin_family u).1
  target := (X.spin_family v).1
  weight := boostFactor_ne _ _
  law hb hc hx wx := by
    rw [(X.spin_on v hc.le _).1,(X.spin_on u hb.le _).1,X.transform_between g hb hc hx wx,h]
    rfl

theorem SpinTurn.right (h : SpinTurn X g E u v) :
    BandTurn X.action g (boostFactor E (1/2))
      (fun d => X.spinBandBar d u) (fun d => X.spinBandBar d v) where
  source := (X.spin_family u).2
  target := (X.spin_family v).2
  weight := boostFactor_ne _ _
  law hb hc hx wx := by
    rw [(X.spin_on v hc.le _).2,(X.spin_on u hb.le _).2,X.transform_between g hb hc hx wx,h.bar]
    rfl

#print axioms XuGap.ContinuumSector.transform_between
#print axioms XuGap.SpinTurn.left
#print axioms XuGap.SpinTurn.right

end XuGap
