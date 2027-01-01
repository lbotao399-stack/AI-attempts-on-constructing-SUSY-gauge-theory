import NativeBound.Build

/-! Connect exactly the constructed family to the input of the charge test. Local rotation is needed only eventually. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {B : Label →ₗ[ℂ] Raw} {D : Renormalization tr}

def Turns (A : Design tr) : Prop := ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
  ∃ u : A.live d i N, PhysicalTurn (A.run d i N u)

theorem Turns.release (a : Turns A) : WeightTurn.Release A.live := by
  intro k
  filter_upwards [a k] with j h
  filter_upwards [h] with n b
  obtain ⟨u,_⟩ := b
  exact u

theorem Uses.fits (h : Uses D A B) {v : Label} (p : WeightTurn.PureWeight d v)
    (u : A.live d i N) :
    Fits (A.run d i N u).weighted D i v := by
  intro γ U x
  change exterior _ (LatticeGap.polyAt (tr.a N) U x
    ((D.ren i N v - (A.run d i N u).weighted.native v) γ)) = 0
  rw [h.active p u,sub_self,Finsupp.zero_apply,map_zero,map_zero]

theorem Uses.fixed (h : Uses D A B) (a : Turns A) :
    NativeFlow.Fixed D A.w A.r A.q A.K := by
  intro n
  filter_upwards [a n] with j b
  filter_upwards [b] with m f
  obtain ⟨u,g⟩ := f
  refine ⟨A.run n j m u,g,fun k => ?_⟩
  exact (integrated_iff _ g.rotates.1 (roster_pure _ k)).mpr (h.fits (roster_pure _ k) u)

theorem Estimated.exterior (a : Estimated A) (b : WeightTurn.Lift B) (h : Turns A) :
    ∃! D : Renormalization tr, Uses D A B ∧ ∀ G, NullTwist.exteriorTest D G := by
  obtain ⟨D,e,u⟩ := a.build b
  exact ⟨D,⟨e,(e.fixed h).exterior⟩,fun _ k => u _ k.1⟩

end NativeBound

#print axioms NativeBound.Turns.release
#print axioms NativeBound.Uses.fits
#print axioms NativeBound.Uses.fixed
#print axioms NativeBound.Estimated.exterior
