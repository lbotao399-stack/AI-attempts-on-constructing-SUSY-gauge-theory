import SeedReserves.Native

/-! Inner payment on a single physical owner from the true native rows, typed tests, comparison boxes and the joint remaining loss price. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualOwnerFineAbsorption851
  ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d : ℝ}
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C) {box : ℝ} {J : ℕ}
variable {region : Finset C} (R : Boxes X region box J)
variable {P N Y I : Type} [DecidableEq Y] (seeds : Finset I)

variable [DecidableEq F] [DecidableEq C] (Ak : Finset K)
    {r σ U H : ℝ} (N₀ : Native X f W δ r)

include N₀ in
theorem actual (h : Floor X f W c a b d)
    (delay : Late r X.t u σ W box δ U H a c J)
    (hr : X.rsel*Real.log (2/X.t) ≤ r) (stay : Closed X Af r)
    (links : Contains X Af Ab Ac R u) (A : Witnesses X Af Ab Ac seeds P N Y f W)
    (cost : lossOwner X Ac δ ≤ charge X Af Ab W b d + H*r^4*X.t^2*many X Af Ab u +
      U*r^4*X.t*((r*u)^2+Real.exp (-σ*r))*seeds.card) :
    2*c*X.t^2*seeds.card ≤ rawOwner X Af Ab Ac Ak :=
  absorb delay h.time.le h.seed.le
    (sharing X Af Ab Ac R seeds A (h.time.le.trans delay.fine) delay.box links)
    (positive X h Af Ab Ac δ delay.fine delay.noise) cost
    (gross X N₀ Af Ab Ac Ak h hr stay)

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.actual
