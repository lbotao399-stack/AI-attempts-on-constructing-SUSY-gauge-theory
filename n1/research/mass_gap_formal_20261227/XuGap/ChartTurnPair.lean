import XuGap.TurnPair
import XuGap.PointTurn
import XuGap.ChargeScale

/-!
# The actual two-site tensor in any two frames
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {a b a' b' : V} {x' y' : Spatial} {g : Λ} {z w : ℂ}
  {p q : Bool} {u v : WeylPair} {i j : ℝ} {T : SpinFrame Z u v}

theorem PointTurn.pair (ha : PointTurn C g z a a') (hb : PointTurn C g w b b')
    (hz : z ≠ 0) (hw : w ≠ 0) (s : SingleParity F p a) (t : SingleParity F q b)
    (kx : Z.action.position g (spaceVector x) = spaceVector x')
    (ky : Z.action.position g (spaceVector y) = spaceVector y')
    (h : x ≠ y) (k : x' ≠ y') :
    SliceTurn Z.action g e (z*w) (C.pair e h a b) (C.pair e k a' b') := by
  let r := ‖y-x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  have hs : 6*(r+r) < ‖y-x‖ := by unfold r; linarith
  intro c d r₁ r₂ hc hd h₁ h₂ h₃ h₄
  exact (C.approx s e hr).turn_pair (C.approx t e hr) hr hs
    (C.coherent a e) (C.coherent b e)
    (CoherentSlice.site (C.coherent a' e) x')
    (CoherentSlice.site (C.coherent b' e) y') hz hw
    (SliceTurn.atSite (ha.slice e) kx) (SliceTurn.atSite (hb.slice e) ky)
    (C.pair_sum e k a' b') hc hd h₁ h₂ h₃ h₄

theorem SpinFrame.separation.neg (k : T.separation x y) : T.separation (-x) (-y) := by
  intro E
  rw [map_neg,map_neg,k E,map_neg]

theorem SpinFrame.separation.nonzero (k : T.separation x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro h
  have a := k physicalUnit
  rw [h,map_zero] at a
  have b := (Z.action.position _).injective (a.trans (map_zero _).symm)
  have c := congrArg norm b
  rw [spaceVector_norm,norm_zero,norm_eq_zero] at c
  exact hx c

#print axioms XuGap.PointTurn.pair
#print axioms XuGap.SpinFrame.separation.neg
#print axioms XuGap.SpinFrame.separation.nonzero

end XuGap
