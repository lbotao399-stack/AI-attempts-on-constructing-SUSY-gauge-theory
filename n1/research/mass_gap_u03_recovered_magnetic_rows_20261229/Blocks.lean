import Recovered.Slots
import XuGap.ActualNativeColorMatrix

/-! One before-transport spin-color block per original roster term. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)

/-- Slots and path labels are taken from the same literal roster at this stage. -/
structure BlockMap (T : RootedRoster k a) (n : ℕ) where
  sites : Site n ≃ T.X
  mark : T.M → LoopSlot n
  lengths : charged T.F T.d T.ρ mark
  block : T.X → T.X → T.L → COp
  left : T.X → T.X → T.L → COp
  right : T.X → T.X → T.L → COp
  same : ∀ x y l, ‖block x y l‖ = ‖T.F.coefficient x y l‖
  unitL : ∀ x y l, ‖left x y l‖ ≤ 1
  unitR : ∀ x y l, ‖right x y l‖ ≤ 1

def BlockMap.value (P : BlockMap T n) (x y : T.X) (l : T.L) :=
  P.left x y l * P.block x y l * P.right x y l

def BlockMap.family (P : BlockMap T n) : Family (Slot n) T.M T.L k where
  coefficient i j l := colorEntry (P.value (P.sites i.1) (P.sites j.1) l)
    (i.2.2,i.2.1) (j.2.2,j.2.1)
  marks i j l := T.F.marks (P.sites i.1) (P.sites j.1) l
  degree i j l := T.F.degree (P.sites i.1) (P.sites j.1) l

def BlockMap.read (P : BlockMap T n) (A : Config n) : Op n :=
  P.family.read (sample A P.mark)

def BlockMap.entry (P : BlockMap T n) (A : Config n) (i j : Slot n) (l : T.L) :=
  eval (sample A P.mark) (P.family.coefficient i j l) (P.family.marks i j l)

theorem original_read (P : BlockMap T n) (A : Config n) (i j : Slot n) :
    P.read A i j = ∑' l,
      colorEntry (P.value (P.sites i.1) (P.sites j.1) l) (i.2.2,i.2.1) (j.2.2,j.2.1) *
      ((T.F.marks (P.sites i.1) (P.sites j.1) l).map (sample A P.mark)).prod := rfl

#print axioms XuGap.MagneticGrid.Recovered.BlockMap
#print axioms XuGap.MagneticGrid.Recovered.BlockMap.value
#print axioms XuGap.MagneticGrid.Recovered.BlockMap.family
#print axioms XuGap.MagneticGrid.Recovered.BlockMap.read
#print axioms XuGap.MagneticGrid.Recovered.BlockMap.entry
#print axioms XuGap.MagneticGrid.Recovered.original_read

end XuGap.MagneticGrid.Recovered
end
