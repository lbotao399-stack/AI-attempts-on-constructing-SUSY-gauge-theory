import SeaDisk.Unmarked
import SeaDisk.BrightBounds
import SeaDisk.Hierarchy

/-! A one-sided test solely on the zero-mass, globally contact-ordered moments produces an admissible reference at a specified power. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

def GlobalBound (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N),
    (globalMoment (tr.size i N) (tr.β i N) j).re ≤ (j.factorial:ℝ)*(scale tr N ^ b)^j

theorem coeff_global (hn : Even n) (β : ℝ) (j : ℕ) :
    (globalMoment n β j).re = (j.factorial:ℝ)*‖(relative n β).coeff j‖ := by
  conv_lhs => rw [axis_norm (global_moment_positive hn β j),Complex.ofReal_re,← global_jet,
    jetAt,norm_mul,Complex.norm_natCast,mul_comm]

theorem global_upper (hn : Even n) (β : ℝ) (j : ℕ) (v : ℝ) :
    (globalMoment n β j).re ≤ (j.factorial:ℝ)*v ↔ ‖(relative n β).coeff j‖ ≤ v := by
  rw [coeff_global hn β j]
  have f : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact ⟨fun h => le_of_mul_le_mul_left h f,fun h => mul_le_mul_of_nonneg_left h f.le⟩

theorem GlobalBound.reference (h : GlobalBound tr i) : ∃ M, Reference tr i M := by
  obtain ⟨b,t⟩ := h
  refine ⟨fun N => tr.a N^(1+b),⟨?_,?_,?_⟩⟩
  · filter_upwards [fine tr] with N g
    exact ⟨pow_pos (tr.a_pos N) _,pow_le_one₀ (tr.a_pos N).le g⟩
  · simpa only [scale,inv_pow] using (growth_scale tr).pow (1+b)
  · apply (growth_const tr 2).mono
    filter_upwards [t,tr.a_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with N p q
    have e := (tr.lattice i N).even
    have a := (relative_bright e (tr.β i N)).cap (relative_bound_degree _ _)
      (pow_nonneg (tr.a_pos N).le (1+b)) (pow_nonneg (scale_pos tr N).le b)
      (by rw [mul_comm,power_cancel,pow_one]; exact le_of_lt q)
      (fun j hj => (global_upper e _ _ _).mp (p j hj))
    rw [relative_real] at a
    exact ⟨by positivity,a⟩

#print axioms SeaDisk.GlobalBound
#print axioms SeaDisk.coeff_global
#print axioms SeaDisk.global_upper
#print axioms SeaDisk.GlobalBound.reference

end SeaDisk
end
