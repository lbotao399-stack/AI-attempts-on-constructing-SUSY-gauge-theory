import XuGap.OrbitSamples

/-!
# Closure of continuous finite expansions under linear operations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]
    {f g : X → V}

theorem FiniteOrbit.of_index {α : Type} [Fintype α] (u : α → V) (c : α → X → ℂ)
    (h : ∀ i, Continuous (c i)) (e : ∀ x, (∑ i, c i x • u i) = f x) :
    FiniteOrbit f := by
  let b := (Fintype.equivFin α).symm
  refine ⟨_,fun i => u (b i),fun i => c (b i),fun i => h _,fun x => ?_⟩
  exact (b.sum_comp (fun i => c i x • u i)).trans (e x)

theorem FiniteOrbit.line (v : V) {c : X → ℂ} (h : Continuous c) :
    FiniteOrbit (fun x => c x • v) :=
  FiniteOrbit.of_index (fun _ : Unit => v) (fun _ => c) (fun _ => h) (by simp)

theorem FiniteOrbit.const (v : V) : FiniteOrbit (fun _ : X => v) := by
  simpa using FiniteOrbit.line v (continuous_const (X := X) (y := (1:ℂ)))

theorem FiniteOrbit.add (a : FiniteOrbit f) (b : FiniteOrbit g) :
    FiniteOrbit (fun x => f x + g x) := by
  obtain ⟨n,u,c,h,e⟩ := a
  obtain ⟨m,v,d,k,l⟩ := b
  refine FiniteOrbit.of_index (Sum.elim u v) (Sum.elim c d) ?_ ?_
  · rintro (i|i)
    · exact h i
    exact k i
  intro x
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (e x) (l x)

theorem FiniteOrbit.scalar (a : FiniteOrbit f) {c : X → ℂ} (h : Continuous c) :
    FiniteOrbit (fun x => c x • f x) := by
  obtain ⟨n,u,d,k,e⟩ := a
  refine ⟨n,u,fun i x => c x * d i x,fun i => h.mul (k i),fun x => ?_⟩
  change (∑ i, (c x * d i x) • u i) = c x • f x
  rw [← e x,Finset.smul_sum]
  simp only [smul_smul]

theorem FiniteOrbit.sum {α : Type} (s : Finset α) {F : α → X → V}
    (a : ∀ i, FiniteOrbit (F i)) : FiniteOrbit (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using FiniteOrbit.const (X := X) (0:V)
  | @insert i s hi h =>
    simp only [Finset.sum_insert hi]
    exact (a i).add h

#print axioms XuGap.FiniteOrbit.of_index
#print axioms XuGap.FiniteOrbit.line
#print axioms XuGap.FiniteOrbit.const
#print axioms XuGap.FiniteOrbit.add
#print axioms XuGap.FiniteOrbit.scalar
#print axioms XuGap.FiniteOrbit.sum

end XuGap
