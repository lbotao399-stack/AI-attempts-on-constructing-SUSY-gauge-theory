import TargetBilinearContacts.Period

/-! A compactly supported smooth test whose two parity sums add to exactly one at every point. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology
noncomputable section
variable {d : ℝ}
def profile (hd : 0 < d) (x : Space) : ℂ := ((window hd x / denom hd x : ℝ) : ℂ)

theorem profile_support (hd : 0 < d) : HasCompactSupport (profile hd) := by
  refine (window hd).hasCompactSupport.mono' ?_
  intro x h
  apply subset_tsupport
  intro z
  apply h
  simp [profile, z]

theorem profile_smooth (hd : 0 < d) : ContDiff ℝ ∞ (profile hd) :=
  Complex.ofRealCLM.contDiff.comp ((window hd).contDiff.div (smooth hd)
    (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (floor_one hd x))))

def unitTest (hd : 0 < d) : Test := (profile_support hd).toSchwartzMap (profile_smooth hd)

theorem unit_support (hd : 0 < d) : HasCompactSupport (unitTest hd : Space → ℂ) :=
  profile_support hd

theorem unit_period (hd : 0 < d) (x : Space) :
    wrapped d true (unitTest hd) x + wrapped d false (unitTest hd) x = 1 := by
  obtain ⟨S,hS⟩ := box hd x
  have h := hS x (by simp)
  let W := fun (b : Bool) (m : Cell) => if decide (Even (∑ i, m i)) = b then
    profile hd (x + move d m) else 0
  have k (b : Bool) (m : Cell) (hm : m ∉ S) : W b m = 0 := by
    simp [W, profile, h m hm]
  change (∑' m, W true m) + (∑' m, W false m) = 1
  rw [tsum_eq_sum (k true), tsum_eq_sum (k false), ← Finset.sum_add_distrib]
  have e (m : Cell) :
      W true m + W false m = ((window hd (x+move d m) : ℝ) : ℂ) / (denom hd x : ℂ) := by
    simp only [W, profile, translate, Complex.ofReal_div]
    cases decide (Even (∑ i, m i)) <;> simp
  simp_rw [e]
  have en : denom hd x = ∑ m ∈ S, window hd (x + move d m) := tsum_eq_sum h
  rw [← Finset.sum_div, ← Complex.ofReal_sum, ← en]
  exact div_self (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (floor_one hd x))))

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.profile
#print axioms TargetBilinearContacts.profile_support
#print axioms TargetBilinearContacts.profile_smooth
#print axioms TargetBilinearContacts.unitTest
#print axioms TargetBilinearContacts.unit_support
#print axioms TargetBilinearContacts.unit_period
