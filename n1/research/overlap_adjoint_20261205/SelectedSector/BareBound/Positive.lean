import BareBound.RealLaw

/-! The massless endpoint uses the four antiperiodic flat shifts in U02. At positive mass, vanishing of the weighted vacuum forces gauge density zero and hence also kills the massless integrand. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open ActualU2ChargeOrientation ActualU2GaugeMass ActualU2VacuumSign
open ActualU2EndpointBridge ActualU2FlatInvertibility
open WeightedTree (partition)
variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n)

theorem zero_mass (g : 2 ≤ n) (e : Even n) :
    0 < (denominator (n:=n) β masslessTuning).re :=
  original_massless_denominator_positive_of_flat_overlap_unit ⟨n,g,e⟩ β
    (flat_overlap_unit ⟨n,g,e⟩ β)

theorem denominator_pos (g : 2 ≤ n) (e : Even n) (h : 0 ≤ m) (hm : m ≤ 1) :
    0 < (denominator (n:=n) β m).re := by
  rcases h.eq_or_lt with h|h
  · subst m
    exact zero_mass β g e
  have hi := vacuum_integrable (n:=n) β m
  change 0 < Complex.reCLM (∫ U, partition β m U ∂linkMeasure n)
  rw [← Complex.reCLM.integral_comp_comm hi]
  have a : 0 ≤ (fun V : Config n => Complex.reCLM (partition β m V)) :=
    fun V => vacuum_nonneg β m V g e h.le hm
  have b := integral_nonneg (μ:=linkMeasure n) a
  refine lt_of_le_of_ne b ?_
  intro f
  have c := (integral_eq_zero_iff_of_nonneg a (Complex.reCLM.integrable_comp hi)).mp f.symm
  have z : denominator (n:=n) β masslessTuning = 0 := by
    change (∫ V, partition β masslessTuning V ∂linkMeasure n) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [c] with V hV
    by_cases d : gaugeDensity β V = 0
    · simp [partition,d]
    exact False.elim ((vacuum_positive β m V g e h hm d).ne' hV)
  exact (zero_mass β g e).ne' (congrArg Complex.re z)

theorem denominator_ne (g : 2 ≤ n) (e : Even n) (h : 0 ≤ m) (hm : m ≤ 1) :
    denominator (n:=n) β m ≠ 0 :=
  fun z => (denominator_pos β m g e h hm).ne' (congrArg Complex.re z)

end
end XuGap.BareBound
#print axioms XuGap.BareBound.zero_mass
#print axioms XuGap.BareBound.denominator_pos
#print axioms XuGap.BareBound.denominator_ne
