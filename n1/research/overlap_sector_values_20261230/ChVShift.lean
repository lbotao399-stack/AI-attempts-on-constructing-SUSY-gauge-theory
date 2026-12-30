import ChVClaim
import QlBundle

/-!
# Translation stability of the chiral kernel entails no further covariance input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem closed_move (s : Seed T) (d : ChargeLift.Data T) {v : T.U.smooth}
    (h : Closed T v) (x : E4) : Closed T (T.U.move x v) := by
  intro a
  apply Subtype.ext
  apply total s
  intro P p
  let w := P T.Ω
  have l : w ∈ T.localVectors := (vector_iff w).mpr ⟨P,p,rfl⟩
  have eq := ChargeLift.shift s (ChargeLift.direct d a) (-x) w l
  change ⟪(w : T.H),(T.Qb a (T.U.move x v) : T.H)⟫_ℂ = ⟪(w : T.H),(0 : T.H)⟫_ℂ
  rw [d.star]
  change -⟪(T.Q a w : T.H),T.U.trans x v⟫_ℂ = _
  rw [Move.inner_trans]
  change -⟪(T.U.move (-x) (T.Q a w) : T.H),(v : T.H)⟫_ℂ = _
  rw [← eq,← d.star,h,Submodule.coe_zero,inner_zero_right,inner_zero_right]

theorem closed_fixed (d : ChargeLift.Data T) {v : T.U.smooth}
    (h : Fixed T v) : Closed T v := fun a => (ChargeLift.kills d v h a).2

#print axioms ChiralValues.closed_move
#print axioms ChiralValues.closed_fixed
end ChiralValues
