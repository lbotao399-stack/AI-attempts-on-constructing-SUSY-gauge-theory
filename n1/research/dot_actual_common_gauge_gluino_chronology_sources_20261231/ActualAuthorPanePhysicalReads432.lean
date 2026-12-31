import Paper.Index
import YM.CF.Skye.Can

/-! Exact author matrix-coordinate bridge for a doubled Pane. The existing Paper.Index
supplies the matter-basis and hard-link identities; no new gauge integration assumed. -/
noncomputable section
set_option autoImplicit false
namespace Paper

open YM YM.CF YM.CF.SU YM.CF.Skye YM.CF.Cube YM.Lattice

lemma actualToOfE432 (g : E) : toE (ofE g) = g := by
  apply SU.group.mat_injective
  rfl

def actualPaneToPhysical432 (n : Side) (V : Pane n) : GaugeField (n*2) :=
  fun e => ofE (V e)

def actualPaneFromPhysical432 (n : Side) (U : GaugeField (n*2)) : Pane n :=
  fun e => toE (U e)

def actualPanePhysicalEquiv432 (n : Side) : Pane n ≃ GaugeField (n*2) where
  toFun := actualPaneToPhysical432 n
  invFun := actualPaneFromPhysical432 n
  left_inv V := funext fun e => actualToOfE432 (V e)
  right_inv U := funext fun e => of_to (U e)

lemma actualPanePhysicalHardRead432 (n : Side) (V : Pane n) :
    (fun e => ofE (Cube.links (N:=n) V e)) =
      fermionLinks (actualPanePhysicalEquiv432 n V) := by
  change (fun e => ofE (Cube.links (N:=n) V e)) =
    fermionLinks (actualPaneToPhysical432 n V)
  have h : (fun e => toE (actualPaneToPhysical432 n V e)) = V :=
    funext fun e => actualToOfE432 (V e)
  have hs := links_is (N:=n) (actualPaneToPhysical432 n V)
  rw [h] at hs
  exact hs

lemma actualPanePhysicalFaceRead432 (n : Side) (V : Pane n)
    (p : Face (Per (More n))) :
    ofE (faceValue V p) =
      plaquette (actualPanePhysicalEquiv432 n V) p.1 p.2.val.1 p.2.val.2 := by
  exact around_of V p.1 p.2.val.1 p.2.val.2

-- Site and support are the identical native type, not a projection to MID.
abbrev actualPanePhysicalSupport432 (n : Side) := Finset (Lattice (n*2))

lemma actualPanePhysicalCover432 (n : Side) (B : ℕ)
    (X : Support (More n)) :
    coverNumber B X =
      coverNumber (n:=n*2) B (show actualPanePhysicalSupport432 n from X) := rfl

end Paper
