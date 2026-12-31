import OddVacuum.Rates

/-! A scalar derivative test is equivalent to uniform control over a class of insertions, including cutoff-dependent slot choices. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Compact

variable {tr : Trajectory} {i j : ℕ}

def Uniform (tr : Trajectory) (i j : ℕ) : Prop :=
  ∀ g, Grows tr g → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    ∀ A, UnitTest (regulator tr i N) j A →
      |g N| * ‖bad (regulator tr i N) A‖ < ε

def OddTail (tr : Trajectory) (i j : ℕ) : Prop :=
  Swift tr (fun N => sizeAt (regulator tr i N) j)

theorem to_uniform (o : Odd j) (h : OddTail tr i j) : Uniform tr i j := by
  intro g b ε p
  filter_upwards [h _ (b.mul (growth_const tr (cost j))) ε p,available tr i j]
    with N l e
  intro A a
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (upper (regulator tr i N) e.1 o e.2 A a) (abs_nonneg _)) ?_
  rw [← mul_assoc]
  simpa only [abs_mul,abs_of_pos (cost_pos j)] using l

theorem of_uniform (o : Odd j) (h : Uniform tr i j) : OddTail tr i j := by
  intro g b ε p
  filter_upwards [h _ (b.mul (volume_growth tr i j)) ε p] with N l
  let r := regulator tr i N
  obtain ⟨xs,a,_,t⟩ := literal r o
  have q := l _ (test_unit r xs a)
  have v : sizeAt r j ≤ ‖globalMoment r.geometry.n r.beta j‖ := by
    rw [sizeAt,← global_jet,jetAt,norm_mul,Complex.norm_natCast]
    exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos j)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (v.trans t) (abs_nonneg (g N))) ?_
  rw [← mul_assoc]
  have nn : 0 ≤ (6*(tr.size i N:ℝ)^4)^j := by positivity
  rw [abs_mul,abs_of_nonneg nn] at q
  exact q

theorem uniform_iff (o : Odd j) : Uniform tr i j ↔ OddTail tr i j :=
  ⟨of_uniform o,to_uniform o⟩

end OddVacuum

#print axioms OddVacuum.to_uniform
#print axioms OddVacuum.of_uniform
#print axioms OddVacuum.uniform_iff
