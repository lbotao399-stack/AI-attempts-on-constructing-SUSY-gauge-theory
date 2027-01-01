import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace ActualOldRPMidpointSign
theorem nonincreasing_of_midpoint_tail (A : ℝ → ℝ)
    (mid : ∀ r s : ℝ, 0 < r → 0 < s → 2 * A ((r+s)/2) ≤ A r + A s)
    (M : ℝ) (tail : ∀ r : ℝ, 1 ≤ r → A r ≤ M) :
    ∀ r s : ℝ, 0 < r → r ≤ s → A s ≤ A r := by
  intro r s hr hrs
  by_contra! hbad
  have hne:r≠s := by intro h; rw [h] at hbad; exact (lt_irrefl _ hbad)
  let d := s-r
  have hd:0<d := sub_pos.mpr (lt_of_le_of_ne hrs hne)
  let F := fun n:ℕ=>A (r+(n:ℝ)*d)
  have hF0 : F 0=A r := by simp [F]
  have hF1 : F 1=A s := by unfold F; norm_num; congr 1; dsimp [d]; ring
  have hstep (n:ℕ) : F (n+1)-F n≤F (n+2)-F (n+1) := by
    have h := mid (r+(n:ℝ)*d) (r+((n+2:ℕ):ℝ)*d)
      (by positivity) (by positivity)
    have he : (r+(n:ℝ)*d+(r+((n+2:ℕ):ℝ)*d))/2 = r+((n+1:ℕ):ℝ)*d := by push_cast; ring
    rw [he] at h
    change A (r+((n+1:ℕ):ℝ)*d)-A (r+(n:ℝ)*d)≤
      A (r+((n+2:ℕ):ℝ)*d)-A (r+((n+1:ℕ):ℝ)*d)
    linarith
  have hinc (n:ℕ) : F 1-F 0≤F (n+1)-F n := by
    induction n with
    | zero=>simp
    | succ n ih=>exact ih.trans (hstep n)
  have hlow (n:ℕ) : F 0+(n:ℝ)*(F 1-F 0)≤F n := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [Nat.cast_succ]; linarith [hinc n]
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((1-r)/d) ((M-A r)/(A s-A r)))
  have hn1 := (div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt hn)
  have hn2 := (div_lt_iff₀ (sub_pos.mpr hbad)).mp ((le_max_right _ _).trans_lt hn)
  have htail := tail (r+(n:ℝ)*d) (by linarith)
  have hh := hlow n
  rw [hF0,hF1] at hh
  change A r+(n:ℝ)*(A s-A r)≤A (r+(n:ℝ)*d) at hh
  linarith
end ActualOldRPMidpointSign
#print axioms ActualOldRPMidpointSign.nonincreasing_of_midpoint_tail
