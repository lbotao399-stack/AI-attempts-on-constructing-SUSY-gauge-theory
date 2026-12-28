import XuGap.OrbitLinear

/-!
# Finite continuous orbits under a family of linear maps
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]
    {f g : X → V}

variable {U : Type} [AddCommGroup U] [Module ℂ U]

theorem FiniteOrbit.linear {v : X → U} (p : FiniteOrbit v) (A : X → U →ₗ[ℂ] V)
    (h : ∀ y, FiniteOrbit fun x => A x y) : FiniteOrbit (fun x => A x (v x)) := by
  obtain ⟨n,b,c,d,e⟩ := p
  simp only [← e,map_sum,map_smul]
  exact FiniteOrbit.sum _ (fun i => (h (b i)).scalar (d i))

theorem FiniteOrbit.extend {s : Set U} (A : X → U →ₗ[ℂ] V)
    (h : ∀ y ∈ s, FiniteOrbit fun x => A x y) {y : U}
    (hy : y ∈ Submodule.span ℂ s) : FiniteOrbit (fun x => A x y) := by
  induction hy using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simpa using FiniteOrbit.const (X := X) (0:V)
  | add _ _ _ _ a b => simp only [map_add]; exact a.add b
  | smul c _ _ a => simp only [map_smul]; exact a.scalar continuous_const

theorem FiniteOrbit.coords {α : Type} [Fintype α] {y : X → α → ℂ}
    (p : ∀ i, Continuous fun x => y x i) (L : (α → ℂ) →ₗ[ℂ] V) :
    FiniteOrbit fun x => L (y x) := by
  refine FiniteOrbit.of_index (fun i => L (Pi.basisFun ℂ _ i)) (fun i x => y x i) p ?_
  intro x
  have e := congrArg L ((Pi.basisFun ℂ α).sum_repr (y x))
  simpa only [map_sum,map_smul,Pi.basisFun_repr] using e

#print axioms XuGap.FiniteOrbit.linear
#print axioms XuGap.FiniteOrbit.extend
#print axioms XuGap.FiniteOrbit.coords

end XuGap
