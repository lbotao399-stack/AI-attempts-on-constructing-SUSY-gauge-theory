import D4Bridge.ChartPole

/-! A condition on the subgroup preserving one line determines all matrix images of its generator. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (A : Λ →* Module.End ℂ V) (v : V)
def highestLine (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) (v : V) : Prop :=
  ∀ g (t : ℂ), B.matrix g (spinUnit 0) = t • spinUnit 0 → A g v = (conj t)^4 • v

def chartLift (B : SpinKinematics Z.action) (s : Bool) (z : ℂ) : Λ :=
  (B.full _ (chart_unit s z)).choose

theorem lift_matrix (B : SpinKinematics Z.action) (s : Bool) (z : ℂ) :
    B.matrix (chartLift B s z) = chartMatrix s z :=
  (B.full _ (chart_unit s z)).choose_spec

theorem column_scale (h : highestLine B A v) (g r : Λ) (t : ℂ)
    (e : B.matrix g (spinUnit 0) = t • B.matrix r (spinUnit 0)) :
    A g v = (conj t)^4 • A r v := by
  have k := h (r⁻¹*g) t (by
    rw [map_mul, Module.End.mul_apply, e, map_smul, ← Module.End.mul_apply,
      ← map_mul,inv_mul_cancel,map_one,Module.End.one_apply])
  have f := congrArg (A r) k
  rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left,map_smul] at f

theorem chart_transition (h : highestLine B A v) (z : ℂ) (hz : z ≠ 0) :
    A (chartLift B false z) v = (conj z)^4 • A (chartLift B true z⁻¹) v := by
  apply column_scale A v h
  rw [lift_matrix,lift_matrix,chart_north,chart_south]
  ext i
  fin_cases i <;> simp [spinLine,hz]

theorem chart_terms {n : ℕ} {w : Fin n → List SpinEntry} {u : Fin n → V}
    (pr : ∀ g, A g v = ∑ i, spinMonomial (B.matrix g) (w i) • u i)
    (s : Bool) :
    ∃ (a b : Fin n → ℕ) (x : Fin n → V),
      ∀ z, A (chartLift B s z) v = chartSum a b x z := by
  choose a b c e using fun i => monomial_powers s (w i)
  refine ⟨a,b,fun i => c i • u i,fun z => ?_⟩
  rw [pr,lift_matrix]
  simp only [chartSum,e,smul_smul]

#print axioms XuGap.NativeSchwartz.highestLine
#print axioms XuGap.NativeSchwartz.chartLift
#print axioms XuGap.NativeSchwartz.lift_matrix
#print axioms XuGap.NativeSchwartz.column_scale
#print axioms XuGap.NativeSchwartz.chart_transition
#print axioms XuGap.NativeSchwartz.chart_terms
end XuGap.NativeSchwartz
