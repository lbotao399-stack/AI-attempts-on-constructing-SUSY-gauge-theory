import XuGap.PowerTuple
import XuGap.PairedOrbit

/-!
# Uniform control on the rotation orbit from pointwise powers at the pole

Choose actual pairs before applying the Baire argument. The times
beyond which the continuous functionals represent the measurements
may depend on each sampled pair.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open TopologicalSpace
open scoped Uniformity
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [CompleteSpace E] [(𝓤 E).IsCountablyGenerated]
variable {X V : Type} [TopologicalSpace X] [CompactSpace X] [AddCommGroup V] [Module ℂ V]
attribute [local instance] sphere_compact

theorem FixedShape.from_orbit {f : ℝ → UnitSphere₃ → ℂ} {r : ℝ → E → PairValue V}
    {p q : X → V} (hp : FiniteOrbit p) (hq : FiniteOrbit q)
    (u : X → UnitSphere₃) (hu : Function.Surjective u) {x : X → E} (hx : Continuous x)
    (hr : ∀ᶠ t in atTop, ∀ a, f t (u a) = r t (x a) (p a) (q a))
    (h : ∀ a, ∃ L : ℝ → E →L[ℂ] ℂ, TestPowers L ∧
      ∀ᶠ t in atTop, ∀ y, r t y (p a) (q a) = L t y) :
    FixedShape f := by
  obtain ⟨n,s,c,hc,he⟩ := hp.paired hq
  choose L hl hb using fun i => h (s i)
  let z (a : X) (i : Fin n) := c i a • x a
  have hz : Continuous z := continuous_pi fun i => (hc i).smul hx
  apply FixedShape.of_compact u hu hz (TestPowers.tuple L hl)
  filter_upwards [hr,eventually_all.mpr hb] with t ht gt
  intro a
  rw [ht,← he (r t (x a)) a,tupleReading_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gt i]
  simp only [z,map_smul,smul_eq_mul]

#print axioms XuGap.FixedShape.from_orbit

end XuGap
