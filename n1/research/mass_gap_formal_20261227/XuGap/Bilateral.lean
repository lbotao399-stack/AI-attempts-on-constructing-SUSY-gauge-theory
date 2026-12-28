import XuGap.WilsonDrift

/-!
# Putting a displaced field at either of the two sites

The antisymmetric combination is used with an even spectator.
The symmetric combination occurs with a second odd field.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable [Fintype α]
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {L : I → ℝ → SpherePair V} {s a v w : V}
variable (O : WilsonTable E V)
variable {ξ : Momentum → V}

structure Bilateral (A : AngleModes ρ G E) (O : WilsonTable E V)
    (P₀ : Separated I V) (L : I → ℝ → SpherePair V) (ξ : Momentum → V) (v : V) : Prop where
  first : ∀ j, O.weighted A P₀ L (ξ (euclidAxis j)) v
  last : ∀ j, O.weighted A P₀ L v (ξ (euclidAxis j))

def WilsonTable.front (ξ : Momentum → V) (v : V) :=
  O.term A (fun j => ξ (euclidAxis j)) (fun _ => v)

def WilsonTable.rear (ξ : Momentum → V) (v : V) :=
  O.term A (fun _ => v) (fun j => ξ (euclidAxis j))

variable {A O} (e : Bilateral A O P₀ L ξ v)

include e in
theorem Bilateral.diff (k : I) (f : E) :
    ProbeSeries P₀ k (radialSeries O.c) (fun t =>
      ∑ i, ∑ j, pairDiff (A.entry f i j L k t) v (ξ (euclidAxis j)))
      (fun r => O.front A ξ v f r - O.rear A ξ v f r) := by
  simp only [pairDiff,Finset.sum_sub_distrib]
  exact (WilsonTable.drift (v₀ := fun j => ξ (euclidAxis j)) (v₁ := fun _ => v)
    e.first k f).sub (WilsonTable.drift e.last k f)

include e in
theorem Bilateral.sum (k : I) (f : E) :
    ProbeSeries P₀ k (radialSeries O.c) (fun t =>
      ∑ i, ∑ j, pairSum (A.entry f i j L k t) v (ξ (euclidAxis j)))
      (fun r => O.front A ξ v f r + O.rear A ξ v f r) := by
  simp only [pairSum,Finset.sum_add_distrib]
  exact (WilsonTable.drift (v₀ := fun j => ξ (euclidAxis j)) (v₁ := fun _ => v)
    e.first k f).add (WilsonTable.drift e.last k f)

#print axioms XuGap.Bilateral.diff
#print axioms XuGap.Bilateral.sum

end XuGap
