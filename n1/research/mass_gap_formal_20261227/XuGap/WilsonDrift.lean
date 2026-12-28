import XuGap.WilsonMean

/-!
# Wilson tensors with one contracted displacement index

The test includes one power of the radius. Each of the four
Cartesian terms has an ordinary ordered-pair expansion.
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
variable {v₀ v₁ : Fin 4 → V}

def AngleModes.drift (L : I → ℝ → SpherePair V) (v₀ v₁ : Fin 4 → V)
    (f : E) (k : I) (t : ℝ) :=
  ∑ i, ∑ j, A.entry f i j L k t (v₀ j) (v₁ j)

def WilsonTable.term (v₀ v₁ : Fin 4 → V) (f : E) (r : Fin O.n) :=
  ∑ j, O.op r (A.shift f j) (v₀ j) (v₁ j)

variable {A O}

theorem WilsonTable.drift (e : ∀ j, O.weighted A P₀ L (v₀ j) (v₁ j)) (k : I) (f : E) :
    ProbeSeries P₀ k (radialSeries O.c) (A.drift L v₀ v₁ f k) (O.term A v₀ v₁ f) := by
  have h (i : α) := ProbeSeries.total _ _ (fun j => (e j).entry k f i j)
  have g := ProbeSeries.total _ _ h
  have b (r : Fin O.n) : O.term A v₀ v₁ f r =
      ∑ i, ∑ j,
        O.op r (A.shape (G.probe (A.dualTest f i) i j 0)) (v₀ j) (v₁ j) := by
    rw [term,Finset.sum_comm]
    simp only [AngleModes.shift,map_sum,LinearMap.sum_apply]
  unfold ProbeSeries
  simp_rw [b]
  exact g

#print axioms XuGap.WilsonTable.drift

end XuGap
