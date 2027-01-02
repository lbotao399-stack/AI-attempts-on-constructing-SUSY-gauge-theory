import ActualOldOccupiedGuardedPriorBasisPrice432
import ActualOldEmittedPriorRoleBank432

/-! The actual inherited E/K grouped coefficient cap is needed
only on the true nonzero guard support. The original full
unmasked germ need not be controlled on arbitrary rough U.
This is the literal raw/principal/companion source, not a
different guard or numerical support pruning. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}{E K Optional Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [Fintype Mark][LinearOrder Mark][LinearOrder (SignedSlot (Slot N.val))]
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "B"=>Finset (SignedSlot (Slot N.val))
variable (T:Prior)(R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))

theorem actualExplicitVariantBadZeroJan02(c:Copy)(I:Finset Mark)
    (h:R.good c=false∨R.hardE c=0):
    (actualOldOccupiedGuardedPrior432 T R).oldE c I=0:=by
  unfold actualOldOccupiedGuardedPrior432
  rw [actualOldOccupiedEVariantScalarEq432]
  cases hv:R.variant c with
  | raw=>
    rcases h with h|h <;>
      simp [actualOldOccupiedEVariantScalar432,actualOldOccupiedERawScalar432,h]
  | principal=>
    have hr:R.remote c=true:=by simpa [actualOldOccupiedEVariantValid432,hv] using R.valid c
    have hi:R.intE c=0:=by
      by_contra hn
      have hm:=R.principalMargin c hr hn
      rcases h with h|h <;> simp_all
    simp [actualOldOccupiedEVariantScalar432,hi]
  | companion=>
    have hr:R.remote c=true:=by simpa [actualOldOccupiedEVariantValid432,hv] using R.valid c
    have hi:R.intE c=0:=by
      by_contra hn
      have hm:=R.principalMargin c hr hn
      rcases h with h|h <;> simp_all
    rcases h with h|h <;>
      simp [actualOldOccupiedEVariantScalar432,actualOldOccupiedERawScalar432,hi,h]

theorem actualExplicitGuardedEPriceOnSupportJan02(c:Copy)(I:Finset Mark)(b:B)
    (cap:ℝ)(hcap0:0≤cap)
    (hcap:R.good c=true→R.hardE c≠0→‖actualOutputCoefficient b (T.oldE c I)‖≤cap)
    (hh:0≤R.hardE c∧R.hardE c≤1)(hi:0≤R.intE c∧R.intE c≤1):
    ‖actualOutputCoefficient b ((actualOldOccupiedGuardedPrior432 T R).oldE c I)‖≤cap:=by
  by_cases hg:R.good c=true∧R.hardE c≠0
  · exact actualOldOccupiedGuardedEReadPrice432 T R c I b cap
      (hcap hg.1 hg.2) hh hi
  · have he:R.good c=false∨R.hardE c=0:=by
      by_cases h:R.good c=true
      · exact Or.inr (not_not.mp (fun hn=>hg ⟨h,hn⟩))
      · exact Or.inl (Bool.eq_false_of_not_eq_true h)
    rw [actualExplicitVariantBadZeroJan02 T R c I he,map_zero,norm_zero]
    exact hcap0

theorem actualExplicitGuardedKPriceOnSupportJan02(q:K)(I:Finset Mark)(b:B)
    (cap:ℝ)(hcap0:0≤cap)
    (hcap:R.outsideK q=true→R.hardK q≠0→‖actualOutputCoefficient b (T.oldK q I)‖≤cap)
    (hh:0≤R.hardK q∧R.hardK q≤1):
    ‖actualOutputCoefficient b ((actualOldOccupiedGuardedPrior432 T R).oldK q I)‖≤cap:=by
  by_cases hg:R.outsideK q=true∧R.hardK q≠0
  · exact actualOldOccupiedGuardedKReadPrice432 T R q I b cap
      (hcap hg.1 hg.2) hh
  · simp only [actualOldOccupiedGuardedPrior432,if_neg hg,map_zero,norm_zero]
    exact hcap0

end
end Step17Source.Occupied.Marked
