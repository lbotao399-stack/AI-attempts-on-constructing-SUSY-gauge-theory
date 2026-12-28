import XuGap.PeriodicShell

/-!
# Recover one neutral scalar from all rotated readings before integrating
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {G E F Y α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : Filter α} [l.NeBot] {d : α → E} {m : E →ₗ[ℂ] ℂ} {z : ℂ}
    {q : E →ₗ[ℂ] F}

/-- A joint limit in the product topology belongs to the algebraic
range. No norm bound on d and no uniformity in the rotation are needed. -/
theorem orbit_reading (a : G → Module.End ℂ E)
    (closed : ∀ g, Tendsto (fun r => q (a g (d r))) l (𝓝 0))
    (mean : ∀ g, Tendsto (fun r => m (a g (d r))) l (𝓝 z)) :
    ∃ x, ∀ g, q (a g x) = 0 ∧ m (a g x) = z := by
  let T : E →ₗ[ℂ] G → F × ℂ := LinearMap.pi fun g => (q.prod m).comp (a g)
  have lim : Tendsto (fun r => T (d r)) l (𝓝 (fun _ => (0,z))) :=
    tendsto_pi_nhds.mpr fun g => (closed g).prodMk_nhds (mean g)
  haveI := LinearMap.finiteDimensional_range T
  have hr : (fun _ => (0,z)) ∈ LinearMap.range T :=
    (LinearMap.range T).closed_of_finiteDimensional.mem_of_tendsto lim
      (Eventually.of_forall fun r => ⟨d r,rfl⟩)
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hr
  exact ⟨x,fun g => ⟨congrArg Prod.fst (congrFun hx g),congrArg Prod.snd (congrFun hx g)⟩⟩

variable [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y]

/-- E is the centered truncation through dimension six. G includes
the Euclidean rotations and the charge modulo four. b and q are
the two successive restrictions of the same dotted variation.
The exactness input is Ring Theorem 1(b) on invariant fields. -/
structure NeutralRing (G E F Y : Type*) [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [AddCommGroup Y] [Module ℂ Y] where
  μ : Measure G
  probability : IsProbabilityMeasure μ
  left : μ.IsMulLeftInvariant
  act : G → Module.End ℂ E
  action : ∀ g h v, act (g*h) v = act g (act h v)
  identity : ∀ v, act 1 v = v
  integrable : ∀ x, Integrable (fun g => act g x) μ
  b : Y →ₗ[ℂ] E
  q : E →ₗ[ℂ] F
  square : q.comp b = 0
  exactness : ∀ x, (∀ g, act g x = x) → q x = 0 → ∃ y, b y = x

variable (R : NeutralRing G E F Y)

def NeutralRing.average (x : E) := ∫ g, R.act g x ∂R.μ

omit [MeasurableMul G] [NormedSpace ℝ F] [FiniteDimensional ℂ F] in
theorem NeutralRing.test_average {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [CompleteSpace B]
    (T : E →ₗ[ℂ] B) (x : E) :
    T (R.average x) = ∫ g, T (R.act g x) ∂R.μ := by
  letI := FiniteDimensional.complete ℂ E
  exact ((LinearMap.toContinuousLinearMap T).integral_comp_comm (R.integrable x)).symm

omit [NormedSpace ℝ F] [FiniteDimensional ℂ F] in
theorem NeutralRing.invariant (x : E) (g : G) :
    R.act g (R.average x) = R.average x := by
  letI := R.left
  letI := FiniteDimensional.complete ℂ E
  rw [R.test_average]
  simp_rw [← R.action]
  exact integral_mul_left_eq_self (fun h => R.act h x) g

theorem NeutralRing.local_constant
    (closed : ∀ g, Tendsto (fun r => R.q (R.act g (d r))) l (𝓝 0))
    (mean : ∀ g, Tendsto (fun r => m (R.act g (d r))) l (𝓝 z))
    (ward : m.comp R.b = 0) : z = 0 := by
  obtain ⟨x,hx⟩ := orbit_reading R.act closed mean
  letI := R.probability
  letI := FiniteDimensional.complete ℂ F
  have hc : R.q (R.average x) = 0 := by
    rw [R.test_average]
    simp only [(fun g => (hx g).1),integral_zero]
  obtain ⟨y,hy⟩ := R.exactness _ (R.invariant x) hc
  have h : m (R.average x) = z := by
    rw [R.test_average]
    simp [(fun g => (hx g).2)]
  rw [← h,← hy,← LinearMap.comp_apply,ward]
  rfl

#print axioms XuGap.orbit_reading
#print axioms XuGap.NeutralRing.test_average
#print axioms XuGap.NeutralRing.invariant
#print axioms XuGap.NeutralRing.local_constant

end XuGap
