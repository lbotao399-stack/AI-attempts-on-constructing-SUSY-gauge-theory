import SeedAffected.Quiet

/-! Combine the affected price and the complementary patch estimate. The two constants multiplying numbers of anchors can be chosen uniformly above the displayed physical bounds. -/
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

def affectedPrice (L : ℝ) (k : ℕ) := perAnchor X R N D L*k*3^4
def quietPrice (L : ℝ) (k : ℕ) := (k:ℝ)*4*5^4*(32*L^4)

structure Conditions (u L σ b d U P : ℝ) (k : ℕ) : Prop where
  cap : SeedAnnulus.Caps X L
  ranges : Ranges X R Ac p e g r
  stay : Holds X Af Ab Ac p e g r W
  patches : Patches X Ac p e g r u L σ
  count : slots Finset.univ (fun q => {g q}) k
  fine : fineCol X R N D ≤ b
  noise : bondCol X R N D ≤ d
  active : affectedPrice X R N D L k ≤ P
  other : quietPrice L k ≤ U

variable (C₀ : Conditions X R N D Af Ab Ac p e g u L σ b d U P k)
    (delay : Late r X.t u σ W box δ U P a c J) (hv : volume Y) (hw : 0 < W)

include C₀ delay hv hw in
theorem large_cost :
    lossOwner X (active X Ac p e g r u) δ ≤
      charge X Af Ab W b d + P*r^4*X.t^2*many X Af Ab u := by
  have ht := C₀.cap.time.le
  have hr : 1 ≤ r := le_trans (by norm_num) delay.radius
  have fit : X.t ≤ 1 :=
    (delay.fine.trans (le_mul_of_one_le_left (ht.trans delay.fine) hr)).trans delay.chart
  have h := covered X R N Af Ab Ac p e g C₀.ranges (zero_le_one.trans hr)
    C₀.stay (active_sub X Ac p e g (u := u) (r := r))
  refine (cost X R N D Af Ab _ C₀.cap fit hw h C₀.fine C₀.noise).trans
    (add_le_add_right ?_ _)
  have m := active_count X Af Ab Ac p e g hv C₀.count hr C₀.stay delay.fine delay.noise
  have i := perAnchor_nonneg X R N D hw.le (zero_le_one.trans C₀.cap.size)
  refine (mul_le_mul_of_nonneg_left m (mul_nonneg i (sq_nonneg X.t))).trans ?_
  have v := mul_le_mul_of_nonneg_right C₀.active
    (show 0 ≤ r^4*X.t^2*many X Af Ab u by positivity)
  unfold affectedPrice at v
  linarith only [v]

variable {I : Type} (s : Finset I) (sites : I → Finset Y)
    (size : ∀ i, (sites i).card ≤ 4)
    (assigned : ∀ q ∈ Ac, ∃ i ∈ s, ∃ y ∈ sites i, dist (g q) y ≤ 2*r)

omit [DecidableEq F] [DecidableEq B] in
include C₀ delay hv size assigned in
theorem other_cost :
    lossOwner X (other X Ac p e g r u) δ ≤
      U*r^4*X.t*((r*u)^2+Real.exp (-σ*r))*s.card := by
  have ht := C₀.cap.time.le
  have hr : 1 ≤ r := le_trans (by norm_num) delay.radius
  have e := quiet X Ac p e g R C₀.ranges hr delay.fine delay.chart delay.box C₀.cap C₀.patches
  have m := inner_count g hv C₀.count Ac s sites hr size assigned
  refine e.trans ((mul_le_mul_of_nonneg_right m (by positivity)).trans ?_)
  have v := mul_le_mul_of_nonneg_right C₀.other
    (show 0 ≤ r^4*X.t*((r*u)^2+Real.exp (-σ*r))*s.card by positivity)
  unfold quietPrice at v
  linarith only [v]

include C₀ delay hv hw size assigned in
theorem joint :
    lossOwner X Ac δ ≤ charge X Af Ab W b d + P*r^4*X.t^2*many X Af Ab u +
      U*r^4*X.t*((r*u)^2+Real.exp (-σ*r))*s.card := by
  rw [← partition X Ac p e g (r := r) (u := u)]
  exact add_le_add (large_cost X R N D Af Ab Ac p e g C₀ delay hv hw)
    (other_cost X R N D Af Ab Ac p e g C₀ delay hv s sites size assigned)

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.affectedPrice
#print axioms XuGap.SeedAffected.quietPrice
#print axioms XuGap.SeedAffected.Conditions
#print axioms XuGap.SeedAffected.large_cost
#print axioms XuGap.SeedAffected.other_cost
#print axioms XuGap.SeedAffected.joint
