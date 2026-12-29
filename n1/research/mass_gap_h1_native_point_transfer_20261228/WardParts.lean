import D4Bridge.ExteriorEstimates
import XuGap.NativeWardScalar947

/-! Take an arbitrary common finite part of a moving finite-dimensional rotation calculation. Each neutral correction is an actual charge image, even when the underlying coefficients diverge. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type*} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup T] [NormedSpace ℂ T]
    [AddCommGroup X] [Module ℂ X]

theorem vector_prescription (c : FinitePart) (x : ℝ → E) : ∃ z : E, c.HasValue x z := by
  let e := Module.finBasis ℂ E
  have h := c.expansion Finset.univ (fun i t => e.repr (x t) i) e
  simpa only [e.sum_repr] using (show ∃ z : E, c.HasValue
    (fun t => ∑ i, e.repr (x t) i • e i) z from ⟨_,h⟩)

theorem test_finite_part {c : FinitePart} {x : ℝ → E} {v : E}
    (h : c.HasValue x v) (L : E →ₗ[ℂ] ℂ) :
    c.value (fun t => L (x t)) = L v :=
  h ⟨L,L.continuous_of_finiteDimensional⟩

theorem part_linear {c : FinitePart} {x : ℝ → E} {v : E}
    (h : c.HasValue x v) (L : E →ₗ[ℂ] T) :
    c.HasValue (fun t => L (x t)) (L v) :=
  h.map ⟨L,L.continuous_of_finiteDimensional⟩

def rotationMean (a : G → ℂ) (u : G → ℝ → E) (t : ℝ) : E :=
  ∑ g, a g • u g t

theorem ward_parts
    (act : G → E →ₗ[ℂ] E) (a : G → ℂ) (neutral : Submodule ℂ E)
    (b : X →ₗ[ℂ] E) (q : E →ₗ[ℂ] T) (d : ℝ → E) (u : G → ℝ → E)
    (hN : ∀ x, (∑ g, a g • act g x) ∈ neutral)
    (ex : ∀ x ∈ neutral, q x = 0 → ∃ y, b y = x)
    (hr : ∀ g, Tendsto (fun t => u g t - act g (d t)) atTop (𝓝 0))
    (hq : ∀ g, Tendsto (fun t => q (act g (d t))) atTop (𝓝 0))
    (c : FinitePart) : ∃ y, c.HasValue (rotationMean a u) (b y) := by
  obtain ⟨v,hv⟩ := vector_prescription c d
  have eq (g : G) : q (act g v) = 0 :=
    (part_linear (part_linear hv (act g)) q).unique (c.of_limit (hq g))
  obtain ⟨y,hy⟩ := ex _ (hN v) (by simp only [map_sum,map_smul,eq,smul_zero,Finset.sum_const_zero])
  refine ⟨y,?_⟩
  rw [hy]
  have hu (g : G) : c.HasValue (u g) (act g v) := by
    have h := (c.of_limit (hr g)).add (part_linear hv (act g))
    simpa only [sub_add_cancel,zero_add] using h
  exact c.sum Finset.univ (fun g t => a g • u g t) (fun g => a g • act g v)
    fun g => (hu g).smul (a g)

#print axioms XuGap.NativeSchwartz.vector_prescription
#print axioms XuGap.NativeSchwartz.test_finite_part
#print axioms XuGap.NativeSchwartz.part_linear
#print axioms XuGap.NativeSchwartz.rotationMean
#print axioms XuGap.NativeSchwartz.ward_parts
end XuGap.NativeSchwartz
