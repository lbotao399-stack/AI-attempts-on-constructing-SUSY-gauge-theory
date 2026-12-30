import XuGap.ActualNativeTorusWeight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-! Original maximum-distance b-ball at actual native torus site.
Use every true signed integer box displacement; wrapping can only
reduce its number of distinct physical sites. Explicit per-child
site cardinal for Integration(7), not volume of bounding rectangle. -/
noncomputable section
namespace XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open scoped BigOperators
variable {n:ℕ}

def actualBoxOffset (b:ℕ)(r:Fin 4→Fin (2*b+1)):Index:=fun i=>((r i).val:ℤ)-(b:ℤ)
def actualSiteBall (b:ℕ)(x:Site n):Finset (Site n):=
  Finset.univ.image (fun r:Fin 4→Fin (2*b+1)=>torusShift n x (actualBoxOffset b r))

theorem actual_ball_card (b:ℕ)(x:Site n):(actualSiteBall b x).card≤(2*b+1)^4:=by
  classical
  unfold actualSiteBall
  calc
    _≤(Finset.univ:Finset (Fin 4→Fin (2*b+1))).card:=Finset.card_image_le
    _=_:=by simp [Fintype.card_pi]

theorem actual_cover_card (b:ℕ)(cover support:Finset (Site n))
    (h:support⊆cover.biUnion fun x=>actualSiteBall b x):
    support.card≤cover.card*(2*b+1)^4:=by
  classical
  exact (Finset.card_le_card h).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun x _=>actual_ball_card b x))

end XuGap.ActualU03NativeConnectedCoverCard948
end
#print axioms XuGap.ActualU03NativeConnectedCoverCard948.actual_ball_card
#print axioms XuGap.ActualU03NativeConnectedCoverCard948.actual_cover_card
