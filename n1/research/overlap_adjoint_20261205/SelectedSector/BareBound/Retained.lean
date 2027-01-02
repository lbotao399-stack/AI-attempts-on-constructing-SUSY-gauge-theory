import BareBound.Positive

/-! On each actual tree slice the entire real vacuum integrates to the original strictly positive denominator. In particular it remains a genuine probability density after the same single division. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (β m : ℝ) (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
open TreePaths (edges slice haar retained)

open WeightedTree (partition)
variable (g : 2 ≤ l*p) (e : Even (l*p)) (h : 0 ≤ m) (hm : m ≤ 1)

include odd in
theorem slice_vacuum :
    Integrable (partition β m ∘ slice (edges σ l)) (haar (retained (edges σ l))) ∧
    (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))) =
      denominator (n:=l*p) β m := by
  have a := WeightedTree.vacuum_exact β m σ odd
  exact ⟨a.1.mp (vacuum_integrable β m),a.2.symm⟩

include odd g e h hm in
theorem slice_positive :
    0 < (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))).re ∧
    (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))).im = 0 := by
  rw [(slice_vacuum σ odd β m).2]
  exact ⟨denominator_pos β m g e h hm,
    (congrArg Complex.im (denominator_cast (n:=l*p) β m)).symm⟩

def density (v : retained (edges σ l) → SU2) :=
  (partition β m (slice (edges σ l) v)).re / (denominator (n:=l*p) β m).re

include g e h hm in
theorem density_nonneg (v : retained (edges σ l) → SU2) : 0 ≤ density σ β m v :=
  div_nonneg (vacuum_nonneg β m _ g e h hm) (denominator_pos β m g e h hm).le

include odd in
theorem density_integrable :
    Integrable (density (l:=l) σ β m) (haar (retained (edges σ l))) :=
  (Complex.reCLM.integrable_comp (slice_vacuum σ odd β m).1).div_const _

include odd g e h hm in
theorem density_one :
    ∫ v, density σ β m v ∂haar (retained (edges σ l)) = 1 := by
  have a := slice_vacuum σ odd β m
  unfold density
  rw [integral_div]
  change (∫ v, Complex.reCLM ((partition β m ∘ slice (edges σ l)) v)
    ∂haar (retained (edges σ l))) / _ = _
  rw [Complex.reCLM.integral_comp_comm a.1]
  simp only [Function.comp_def]
  rw [a.2]
  exact div_self (denominator_pos β m g e h hm).ne'

end
end XuGap.BareBound
#print axioms XuGap.BareBound.slice_vacuum
#print axioms XuGap.BareBound.slice_positive
#print axioms XuGap.BareBound.density
#print axioms XuGap.BareBound.density_nonneg
#print axioms XuGap.BareBound.density_integrable
#print axioms XuGap.BareBound.density_one
