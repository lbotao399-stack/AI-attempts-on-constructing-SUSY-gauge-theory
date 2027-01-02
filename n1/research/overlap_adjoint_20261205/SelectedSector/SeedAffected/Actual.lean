import SeedAffected.Joint

/-! Inner payment on the native 20r component, including its actual H2 mask, all six raw rows, the transported columns and the full typed incidence count. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualPhysicalRowsBuild851 ActualOwnerMismatchDefectPrice851
  ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851 SeedReserves
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d r L σ box : ℝ} {J : ℕ} {region : Finset C}
variable (R : Boxes X region box J) (N : Native X f W δ r)
variable (D : Data X R)
variable [DecidableEq F] [DecidableEq B] [DecidableEq C]
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C)
open SeedBudget
variable {Y : Type} [PseudoMetricSpace Y] (p : F → Y) (e : B → Y) (g : C → Y)
variable [Fintype Y] {k : ℕ} {U P : ℝ}

variable {I E T : Type} [DecidableEq Y]
    (s : Finset I) (sites : I → Finset Y) (Ak : Finset K)
    (C₀ : Conditions X R N D Af Ab Ac p e g u L σ b d U P k)
    (h : Floor X f W c a b d) (delay : Late r X.t u σ W box δ U P a c J)
    (hv : volume Y) (hr : X.rsel*Real.log (2/X.t) ≤ r) (size : ∀ i, (sites i).card ≤ 4)

include C₀ h delay hv hr size in
theorem actual (stay : Closed X Af r) (A : Witnesses X Af Ab Ac s E T Y f W)
    (assigned : ∀ q ∈ Ac, ∃ i ∈ s, ∃ y ∈ sites i, dist (g q) y ≤ 2*r) :
    2*c*X.t^2*s.card ≤ rawOwner X Af Ab Ac Ak :=
  SeedReserves.actual X Af Ab Ac R s Ak N h delay hr stay
    (contains X R Af Ab Ac p e g C₀.ranges (le_trans (by norm_num) delay.radius)
      C₀.stay delay.fine delay.noise) A
    (joint X R N D Af Ab Ac p e g C₀ delay hv h.noise s sites size assigned)

open ActualInnerOwnerRefinement851 ActualOwnerEnergyBinding851

variable [Fintype I] (aux : K → Y) (o : ActualInnerComponent sites r)

include h delay hv hr size in
theorem inner
    (C₀ : Conditions X R N D (rawOwned (actualInnerMask sites r o) p)
      (rawOwned (actualInnerMask sites r o) e) (rawOwned (actualInnerMask sites r o) g)
        p e g u L σ b d U P k)
    (stay : Closed X (rawOwned (actualInnerMask sites r o) p) r)
    (A : Witnesses X (rawOwned (actualInnerMask sites r o) p)
      (rawOwned (actualInnerMask sites r o) e) (rawOwned (actualInnerMask sites r o) g)
        (actualInnerSeeds sites r o) E T Y f W) :
    2*c*X.t^2*(actualInnerSeeds sites r o).card ≤
      rawOwnedEnergy (actualInnerMask sites r o) p e g aux X.eval := by
  classical
  refine actual X R N D _ _ _ p e g (actualInnerSeeds sites r o) sites
    (rawOwned (actualInnerMask sites r o) aux) C₀ h delay hv hr size stay A ?_
  intro q hq
  obtain ⟨i,hi,h⟩ := (actualInnerMaskMem _ _ _ _).mp (Finset.mem_filter.mp hq).2
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,h⟩

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.actual
#print axioms XuGap.SeedAffected.inner
