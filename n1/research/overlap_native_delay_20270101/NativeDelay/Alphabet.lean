import NativeDelay.Words
import NativeDelay.Agreement

/-! The estimates with the alphabet first require only the per-weight periods. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit GoT
variable {D₀ D₁ : Renormalization (massless tr)}

theorem Implements.alphabet (a : Implements D E J) (c : Implements D' E J)
    (e : WeightTurn.Release E) : Alphabet D D' := by
  intro S
  have h : ∀ᶠ i in atTop, ∀ v ∈ S, ∀ᶠ N in atTop, D.ren i N v = D'.ren i N v :=
    (eventually_all_finite S.finite_toSet).mpr fun v _ => a.raw c e v
  filter_upwards [h] with i p
  exact (eventually_all_finite S.finite_toSet).mpr p

theorem Alphabet.zero (e : Alphabet D D') : Alphabet (atZero D) (atZero D') := e

theorem Alphabet.many (A : Notes tr) (e : Alphabet A.R D₁)
    (h : ManyFieldsO A) : ManyFieldsO (swap A D₁ A.z) := by
  intro S s
  obtain ⟨C,K,r₀,g⟩ := h S s
  refine ⟨C,K,r₀,?_⟩
  filter_upwards [e S,g] with i p f
  intro ε w δ t k u v
  filter_upwards [p,f ε w δ t k u v] with N a b
  rw [word_equal a k] at b
  exact b

theorem Alphabet.filled (A : Notes tr) (e : Alphabet A.R D₁)
    (h : FilledCellsO A) : FilledCellsO (swap A D₁ A.z) := by
  intro S k m δ s t u
  obtain ⟨K,r₀,g,f⟩ := h S k m δ s t u
  refine ⟨K,r₀,g,?_⟩
  filter_upwards [e S,f] with i p a
  intro H b
  filter_upwards [p,a H b] with N x y
  intro w l
  have t := y w l
  have j : ∀ q ∈ w, q.1 ∈ S := by
    intro q hq
    obtain ⟨_,_,r',_⟩ := l.mem hq
    exact r'
  rw [word_equal x j] at t
  exact t

theorem Alphabet.mass (A : Notes tr) (e : Alphabet A.R D₁) (g : Alphabet D D')
    {z : Scalar} (h : MassComparisonO D z A) :
    MassComparisonO D' z (swap A D₁ A.z) := by
  intro S k ρ ε s u
  obtain ⟨r₀,f⟩ := h S k ρ ε s u
  refine ⟨r₀,?_⟩
  filter_upwards [e S,g S,f] with i p q a
  intro η b
  filter_upwards [p,q,a η b] with N x y t
  intro w l
  have H := t w l
  rw [word_equal x l.label,word_equal y l.label] at H
  exact H

end NativeDelay

#print axioms NativeDelay.Implements.alphabet
#print axioms NativeDelay.Alphabet.zero
#print axioms NativeDelay.Alphabet.many
#print axioms NativeDelay.Alphabet.filled
#print axioms NativeDelay.Alphabet.mass
