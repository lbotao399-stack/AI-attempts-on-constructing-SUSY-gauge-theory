import D4Bridge.FiniteShears

/-! Finite-dimensional spans persist under multiplication of two varying families, even with shared parameters. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {Λ X Y : Type} [Group Λ] {A : Λ →* Module.End ℂ V}

def finiteFamily (A : Λ →* Module.End ℂ V) (f : X → Λ) : Prop :=
  ∀ v, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ ∀ z, A (f z) v ∈ S

theorem finite_family_const (A : Λ →* Module.End ℂ V) (g : Λ) :
    finiteFamily A (fun _ : X => g) :=
  fun v => ⟨Submodule.span ℂ ({A g v} : Set V),inferInstance,
    fun _ => Submodule.subset_span (Set.mem_singleton _)⟩

theorem finite_family_comp {f : X → Λ} (a : finiteFamily A f) (s : Y → X) :
    finiteFamily A (fun y => f (s y)) := by
  intro v
  obtain ⟨S,d,h⟩ := a v
  exact ⟨S,d,fun y => h (s y)⟩

theorem finite_family_mul {f g : X → Λ} (a : finiteFamily A f) (b : finiteFamily A g) :
    finiteFamily A (fun x => f x * g x) := by
  intro v
  obtain ⟨P,hP,e⟩ := b v
  let W := Module.finBasis ℂ P
  choose Q d h using fun i => a (W i)
  letI := d
  refine ⟨⨆ i, Q i,inferInstance,fun x => ?_⟩
  let u : P := ⟨A (g x) v,e x⟩
  have k := congrArg P.subtype (W.sum_repr u)
  rw [map_sum] at k
  rw [map_mul,Module.End.mul_apply]
  change A (f x) (P.subtype u) ∈ _
  rw [← k,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ ((le_iSup Q i : Q i ≤ ⨆ j, Q j) (h i x))

#print axioms XuGap.NativeSchwartz.finiteFamily
#print axioms XuGap.NativeSchwartz.finite_family_const
#print axioms XuGap.NativeSchwartz.finite_family_comp
#print axioms XuGap.NativeSchwartz.finite_family_mul
end XuGap.NativeSchwartz
