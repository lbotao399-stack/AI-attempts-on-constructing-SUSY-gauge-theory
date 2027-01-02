import SelectedSector.ConeGenerator
import SelectedSector.GradedPlane
import SelectedSector.ExitSigns

/-! Pair every odd crossing term with its actual diagonal sign.
The spin sign changes once per exit and never at entry. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {A B : Type*} [Ring A] [Algebra ℝ A] [NormedRing B] [Algebra ℂ B]
    [NormedAlgebra ℝ B]
variable (P : GradedPlane A B) {γ : Type} [Fintype γ]
open LatticeGap ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01

def crossingPair (j : Fin 4) (i : Option (Fin 3)) (z : B) : B × B :=
  (z,match i with
    | none => z
    | some k => (-adMatrix (Magnetic.omega j) k k) • z)

theorem crossing_pair (j : Fin 4) (i : Option (Fin 3)) {x : A} (hx : x ∈ P.degree true) :
    crossingPair j i (P.square true x) ∈ conePair P.squares := by
  refine ⟨⟨true,x,hx,rfl⟩,?_⟩
  cases i with
  | none => exact Or.inl rfl
  | some k =>
    obtain ⟨v,hv,sign⟩ := flux_diagonal_sign j
    rcases sign k with e|e <;> simp [crossingPair,hv,e]

def GradedPlane.boundary (j : Fin 4) (i : γ → Option (Fin 3)) (x : γ → A) : B × B :=
  ∑ k, crossingPair j (i k) (P.square true (x k))

theorem GradedPlane.boundary_cone (j : Fin 4) (i : γ → Option (Fin 3))
    {x : γ → A} (hx : ∀ k, x k ∈ P.degree true) :
    P.boundary j i x ∈ coneWords (conePair P.squares) :=
  cone_sum _ _ (fun k => cone_atom (crossing_pair P j (i k) (hx k)))

theorem GradedPlane.evolution [CompleteSpace B]
    (j : Fin 4) (i : γ → Option (Fin 3))
    {x : γ → A} (hx : ∀ k, x k ∈ P.degree true) {a : A} (ha : a ∈ P.degree false)
    {u : ℝ} (hu : 0 ≤ u) (F G : B →L[ℝ] ℂ)
    (test : ∀ p, ∀ y ∈ P.degree p, ‖G (P.square p y)‖ ≤ (F (P.square p y)).re) :
    ‖G (NormedSpace.exp ℝ (u • (P.left a + P.right a + (P.boundary j i x).2)))‖ ≤
      (F (NormedSpace.exp ℝ (u • (P.left a + P.right a + (P.boundary j i x).1)))).re := by
  refine pair_evolution P.unit P.mul (fun t _ => P.interior ha t)
    (P.boundary_cone j i hx) hu F G ?_
  rintro _ ⟨p,y,hy,rfl⟩
  exact test _ _ hy

#print axioms XuGap.SelectedSector.crossingPair
#print axioms XuGap.SelectedSector.crossing_pair
#print axioms XuGap.SelectedSector.GradedPlane.boundary
#print axioms XuGap.SelectedSector.GradedPlane.boundary_cone
#print axioms XuGap.SelectedSector.GradedPlane.evolution
end XuGap.SelectedSector
