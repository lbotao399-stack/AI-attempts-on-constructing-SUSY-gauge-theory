import Recovered.Journey
import Recovered.Labels
import Recovered.Blocks
import Recovered.Term

/-! Build the marked family after the actual path products and pass its paired labels. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
open XuGap.ActualStationaryCompleteRosterHistory948
variable {H : RootedRoster k a}
structure Dressed (H : RootedRoster k a) (n : ℕ) where
  sites : Site n ≃ H.X
  mark : H.M → LoopSlot n
  lengths : intrinsicLengths H mark
  block : H.X → H.X → H.L → COp
  left : H.X → H.X → H.L → Road n
  right : H.X → H.X → H.L → Road n
  size : ∀ x y l, ‖block x y l‖ = ‖H.F.coefficient x y l‖
  pairs : ∀ x y, ∃ e : H.L ≃ H.L, ∀ l,
    partner (block x y l) (block x y (e l)) ∧
    left x y l = left x y (e l) ∧ right x y l = right x y (e l) ∧
    (H.F.marks x y l).Perm (H.F.marks x y (e l))

def Dressed.transport (P : Dressed H n) (A : Config n) : BlockMap H n where
  sites := P.sites
  mark := P.mark
  lengths := intrinsic H.F H.d_nonneg P.lengths
  block := P.block
  left x y l := (P.left x y l).op A
  right x y l := (P.right x y l).op A
  same := P.size
  unitL _ _ _ := road_unit _ _
  unitR _ _ _ := road_unit _ _

theorem labels_transport (P : Dressed H n) (A : Config n) :
    paired (P.transport A).family := by
  intro i j
  obtain ⟨e,u⟩ := P.pairs (P.sites i.1) (P.sites j.1)
  refine ⟨e,fun l => ?_⟩
  obtain ⟨b,L,R,t⟩ := u l
  constructor
  · let x := P.sites i.1
    let y := P.sites j.1
    have z := dressed_partner b (P.left x y l) (P.right x y l) A (i.2.2,i.2.1) (j.2.2,j.2.1)
    change P.left x y l = P.left x y (e l) at L
    change P.right x y l = P.right x y (e l) at R
    change colorEntry ((P.left x y l).op A * P.block x y l * (P.right x y l).op A) _ _ * _ =
      _ * star (colorEntry ((P.left x y (e l)).op A * P.block x y (e l) *
        (P.right x y (e l)).op A) _ _)
    rw [← L,← R]
    exact z
  · exact t

#print axioms XuGap.MagneticGrid.Recovered.Dressed
#print axioms XuGap.MagneticGrid.Recovered.Dressed.transport
#print axioms XuGap.MagneticGrid.Recovered.labels_transport

end XuGap.MagneticGrid.Recovered
end
