import ActualFreshCoherentProfilesJan02
import ActualOldOccupiedPhysicalGuardedPrior432

/-! Exact same held-chart profile insertion for an actual
finite physical hard-link union. This does not decide which
links belong to JΓ: the original per-role mandatory/raw/repair
source establishes that union first. No new numerical weight.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I RR:Type}
 [Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (cchart t:ℝ)(links:Finset (Link N.val))(z:A.used→ℝ)
local notation "Hard"=>actualFreshHardRadiusJan02 (Link:=Link N.val) cchart t
local notation "Hold"=>actualFreshHoldRadiusJan02 (Link:=Link N.val) cchart t
local notation "rad" e=>actualOldOccupiedHeldPhysicalRadius432 A z e

theorem actualIntrinsicHardNonzeroRadiusJan02(h:0<cchart*t)
    (hne:actualOldOccupiedHardProduct432 A Hard links z≠0)
    (e:Link N.val)(he:e∈links):
    rad e<4*cchart*t:=by
  by_contra h'
  have hn:0≤rad e:=Real.sqrt_nonneg _
  have hz:Hard e (rad e)=0:=actualFreshHardZeroJan02 cchart t h e _
    (by rw [abs_of_nonneg hn];exact le_of_not_gt h')
  unfold actualOldOccupiedHardProduct432 at hne
  exact hne (Finset.prod_eq_zero he hz)

/-- On the support of the actual hard product, every held
profile is exactly one, including the hard transition region.
At a zero hard product the insertion is also exact. -/
theorem actualIntrinsicHardHoldInsertionJan02(h:0<cchart*t):
    actualOldOccupiedHardProduct432 A Hold links z*
      actualOldOccupiedHardProduct432 A Hard links z=
        actualOldOccupiedHardProduct432 A Hard links z:=by
  by_cases h0:actualOldOccupiedHardProduct432 A Hard links z=0
  · simp [h0]
  · have hP:actualOldOccupiedHardProduct432 A Hold links z=1:=by
      unfold actualOldOccupiedHardProduct432
      apply Finset.prod_eq_one
      intro e he
      have hn:0≤rad e:=Real.sqrt_nonneg _
      apply actualFreshHoldOnHardSupportJan02 cchart t h e
      rw [abs_of_nonneg hn]
      exact (actualIntrinsicHardNonzeroRadiusJan02 A cchart t links z h h0 e he).le
    rw [hP,one_mul]

/-- Whole component receiver: its actual nonzero full product
implies the actual radius bound on every declared held hard
link, supplied by the original compulsory broad profile or
one original selected raw/companion/forced hard product. On
that exact roster inserting the extra hold cutoff is identity.
This is an implication for the original complete factor,
not a new proof of its nonzero event or derivative budget. -/
theorem actualIntrinsicFullHardHoldInsertionJan02
    (h:0<cchart*t)(v:ℂ)
    (hBound:v≠0→∀e∈links,rad e≤4*cchart*t):
    (actualOldOccupiedHardProduct432 A Hold links z:ℂ)*v=v:=by
  by_cases hv:v=0
  · simp [hv]
  have hP:actualOldOccupiedHardProduct432 A Hold links z=1:=by
    unfold actualOldOccupiedHardProduct432
    apply Finset.prod_eq_one
    intro e he
    have hn:0≤rad e:=Real.sqrt_nonneg _
    apply actualFreshHoldOnHardSupportJan02 cchart t h e
    rw [abs_of_nonneg hn]
    exact hBound hv e he
  rw [hP,Complex.ofReal_one,one_mul]

end
end Step17Source.Occupied.Marked
