import NativeDelay.Words

/-! Reflected products use a common finite maximum after the period, plane and rows are supplied. -/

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

theorem Common.reflection (A : Notes tr) (e : Common A.R D₁)
    (h : ReflectionPositiveO A) : ReflectionPositiveO (swap A D₁ A.z) := by
  filter_upwards [e,h] with i p a
  intro μ δ u n w g c η t
  have f (s s' : Fin n) := one_word p (reflW A.θ μ (w s) ++ w s')
  filter_upwards [a μ δ u n w g c η t,eventually_all.mpr fun s =>
    eventually_all.mpr (f s)] with N y k
  obtain ⟨b,hb,l⟩ := y
  refine ⟨b,hb,?_⟩
  have eq : (∑ s, ∑ s', star (c s) * c s' * wordO A.R A.z i N (reflW A.θ μ (w s) ++ w s')) =
      ∑ s, ∑ s', star (c s) * c s' * wordO D₁ A.z i N (reflW A.θ μ (w s) ++ w s') := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [k s s' A.z]
  rw [eq] at l
  exact l

end NativeDelay

#print axioms NativeDelay.Common.reflection
