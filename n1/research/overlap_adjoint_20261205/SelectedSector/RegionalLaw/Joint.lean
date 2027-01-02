import RegionalLaw.Compensated

/-! Forcing the excess rather than the total energy needs no rough-field moment at the input. Both estimates refer to the original interacting measure at zero mass. -/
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
variable (F : Set (Config n × Config m)) (hF : MeasurableSet F)
    (excess : ∀ U V, (U,V) ∈ F → z + A * energy U I ≤ energy V O)
variable (lo : 2 ≤ n) (even : Even n) (β : ℝ)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "vac" => BlockNoise.vacuum (n:=n) β masslessTuning
open MeasureTheory
local notation "jointLaw" => Measure.prod (linkMeasure n) (linkMeasure m)
variable (spacing : ℝ) (pos : 0 < spacing) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,spacing,pos,β,hβ⟩)
    (rows : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
local notation "word" => BlockNoise.word lo even spacing pos β hβ q

include x hr rh hF excess lo even in
theorem massless :
    (∫ y in F, P y.1 y.2 * vac y.1 ∂jointLaw) / Z ≤ Real.exp (r*(B-z)) := by
  apply (div_le_iff₀ (BareBound.zero_mass β lo even)).mpr
  have h := joint_bound P x hr rh F hF excess (BlockNoise.vacuum_int β masslessTuning)
    (fun U => BareBound.vacuum_nonneg β masslessTuning U lo even le_rfl zero_le_one)
  rwa [BlockNoise.vacuum_total] at h

include x hr rh hF excess rows in
theorem joint_source :
    ‖(∫ y in F, P y.1 y.2 • word y.1 ∂jointLaw) /
        denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (r*(B-z)) * (∫ U, ‖word U‖ ∂linkMeasure n) / Z := by
  have t := BlockNoise.chain (estimate x).chain
  have hn := BareBound.zero_mass β lo even
  have a := BlockNoise.request_integrable lo even spacing pos β hβ q rows
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  refine div_le_div_of_nonneg_right ?_ hn.le
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (le_of_eq ?_) (joint_bound P x hr rh F hF excess a.norm (fun _ => norm_nonneg _))
  exact integral_congr_ae (Eventually.of_forall fun y => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (t.pos _ _).le])

theorem joint_event {t : ℝ} :
    MeasurableSet {y : Config n × Config m | t + A * energy y.1 I ≤ energy y.2 O} :=
  measurableSet_le
    (measurable_const.add (measurable_const.mul
      ((WilsonMoment.energy_cont I).measurable.comp measurable_fst)))
    ((WilsonMoment.energy_cont O).measurable.comp measurable_snd)

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.massless
#print axioms XuGap.RegionalLaw.joint_source
#print axioms XuGap.RegionalLaw.joint_event
