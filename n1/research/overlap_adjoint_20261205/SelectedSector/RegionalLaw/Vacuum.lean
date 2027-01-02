import RegionalLaw.Collar

/-! Normalized U02 vacuum event at the massless endpoint. First retain the exact regional moment, then display the cruder deterministic collar price. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}
variable {d : ℕ} {A B H : ℝ}
variable (x : Run d P I O H A B)
    {r : ℝ} (hr : 0 ≤ r) (rh : r ≤ H)
    (event : Set (Config m)) (he : MeasurableSet event)
    {z : ℝ} (force : ∀ V ∈ event, z ≤ energy V O)
variable (lo : 2 ≤ n) (even : Even n) (β : ℝ)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "vac" => BlockNoise.vacuum (n:=n) β masslessTuning

include x hr rh he force lo even in
theorem vacuum :
    (∫ V in event, push P vac V ∂linkMeasure m) / Z ≤
      Real.exp (r*(B-z)) * (∫ U, vac U * test (r*A) I U ∂linkMeasure n) / Z :=
  div_le_div_of_nonneg_right (unmarked P x hr rh event he force (BlockNoise.vacuum_int β masslessTuning)
    (fun U => BareBound.vacuum_nonneg β masslessTuning U lo even le_rfl zero_le_one))
    (BareBound.zero_mass β lo even).le

include x hr rh he force lo even in
theorem coarse :
    (∫ V in event, push P vac V ∂linkMeasure m) / Z ≤
      Real.exp (r*(B+A*(I.card/14400)-z)) := by
  have y := local_cost β I (BlockNoise.vacuum_int (n:=n) β masslessTuning)
    (fun U => BareBound.vacuum_nonneg β masslessTuning U lo even le_rfl zero_le_one)
    (fun U h => by simp [BlockNoise.vacuum,WeightedTree.partition,h])
    (mul_nonneg hr (estimate x).multiplier)
  rw [BlockNoise.vacuum_total] at y
  refine (vacuum P x hr rh event he force lo even β).trans ?_
  apply (div_le_iff₀ (BareBound.zero_mass β lo even)).mpr
  refine (mul_le_mul_of_nonneg_left y (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc,← Real.exp_add,show r*(B-z)+r*A*(I.card/14400) =
    r*(B+A*(I.card/14400)-z) by ring]

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.vacuum
#print axioms XuGap.RegionalLaw.coarse
