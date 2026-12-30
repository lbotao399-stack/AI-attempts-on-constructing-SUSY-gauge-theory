import XuGap.FilledReading
import XuGap.FilledAction
import XuGap.FilledDerive

/-!
# Producing a finite reading from individual sources and ordered actions

This sufficient criterion can be checked before the integrals.
There is no hypothesis on the sum of mixed arrays, the total
weighted packing, or the value of the filled coefficient.
-/

noncomputable section
open Real
open scoped Classical
namespace XuGap.Filled

variable {ι H : Type} [NormedAddCommGroup H]
    {S : Scale} {B : Data} {P : Plan S B} {k cells N : ℕ} {Y : ℝ}

/-- A finite evaluation of the full homogeneous coefficient, using
the designated normalization of the unmarked background. -/
def OrderedActions (H : Type) [NormedAddCommGroup H]
    (s : Finset ι) (x : ι → Entry (Fin k)) (Y U : ℝ) (v : Finset ι → ℂ) : Prop :=
  ∀ t ∈ s.powerset, v t ≠ 0 →
    (↑t : Set ι).PairwiseDisjoint (fun i => (x i).labels) ∧
    t.biUnion (fun i => (x i).labels) = Finset.univ ∧
    ∃ (j : ℕ) (q : Fin j.factorial → ℂ),
      v t = ((j.factorial:ℝ)⁻¹) • ∑ i, q i ∧
      ∀ i, Evaluated x H t Y U (q i)

theorem OrderedActions.terms {s : Finset ι} {x : ι → Entry (Fin k)}
    {v : Finset ι → ℂ} {U : ℝ} (h : OrderedActions H s x Y U v) (hy : 0 ≤ Y) :
    Terms s x k (Y * U) v := by
  suffices t : Terms s x (Finset.univ : Finset (Fin k)).card (Y*U) v by
    simpa only [Finset.card_univ, Fintype.card_fin] using t
  apply signed_terms
  intro t ht ht'
  obtain ⟨hd,he,j,q,hq,hv⟩ := h t ht ht'
  exact ⟨hd,he,j,q,hq,fun i => Evaluated.estimate x (hv i) hy⟩

theorem Sources.read {Z : Geometry S B.G} {D : ℕ → Sheet (Fin k)}
    (h : Sources Z P.O D N B.C)
    {s : Finset ι} {x : ι → Entry (Fin k)} {v : Finset ι → ℂ}
    (A : Account P D N cells s x) (hy : 0 ≤ Y)
    (hv : OrderedActions H s x Y (exp (cells * B.u)) v) :
    FiniteReading P k cells N Y (∑ a ∈ s.powerset, v a) :=
  ⟨ι,D,s,x,v,h.inputs,⟨A⟩,hv.terms hy,rfl⟩

#print axioms XuGap.Filled.OrderedActions
#print axioms XuGap.Filled.OrderedActions.terms
#print axioms XuGap.Filled.Sources.read

end XuGap.Filled
