import XuGap.BoundedParity
import XuGap.ApartRegions

/-!
# Local algebras in the continuum hypotheses of Appendix C.1

These algebras are given on open regions. A compact smear is affiliated
in any open neighborhood of its support. The causality relation is the
ordinary graded one for homogeneous elements of the open-region algebras.
There is no locality hypothesis on the separately constructed bicommutants
of field closures, and no equality of the two nets is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O V : Set Momentum} {X Y : H →L[ℂ] H}

def commutesWithSet (M : Set (H →L[ℂ] H)) (X : H →L[ℂ] H) :=
  ∀ Y ∈ M, Commute X Y

structure AmbientNet (F : ContinuumFields R ι) where
  alg : Set Momentum → StarSubalgebra ℂ (H →L[ℂ] H)
  mono : ∀ O V, IsOpen O → IsOpen V → O ⊆ V → alg O ≤ alg V
  closed : ∀ O, IsOpen O → ∀ X,
    (∀ Y, commutesWithSet (alg O) Y → Commute X Y) → X ∈ alg O
  graded : ∀ O, IsOpen O → ∀ X ∈ alg O, F.grade.sign * X * F.grade.sign ∈ alg O
  localPair : ∀ O V, IsOpen O → IsOpen V → apart O V → ∀ X ∈ alg O, ∀ Y ∈ alg V,
    ∀ p q, F.grade.matches X p → F.grade.matches Y q →
      X * Y = if p && q then -(Y * X) else Y * X
  affiliated : ∀ (i : ι) (f : SpaceTest), HasCompactSupport ⇑f → ∀ O,
    IsOpen O → tsupport f ⊆ O → ∀ U, commutesWithSet (alg O) U →
      ((F.smear i f).closure R.dense).Stable U U

variable (N : AmbientNet F)

theorem AmbientNet.even (o : IsOpen O) (h : X ∈ N.alg O) :
    F.grade.evenPart X ∈ N.alg O :=
  (N.alg O).smul_mem ((N.alg O).add_mem h (N.graded _ o X h)) _

theorem AmbientNet.odd (o : IsOpen O) (h : X ∈ N.alg O) :
    F.grade.oddPart X ∈ N.alg O :=
  (N.alg O).smul_mem ((N.alg O).sub_mem h (N.graded _ o X h)) _

theorem apart_neighborhoods (hO : IsCompact O) (hV : IsCompact V) (h : apart O V) :
    ∃ U W : Set Momentum, IsOpen U ∧ IsOpen W ∧ O ⊆ U ∧ V ⊆ W ∧ apart U W := by
  let S := {p : Momentum × Momentum | 2 * (p.1 0 - p.2 0)^2 < ‖p.1 - p.2‖^2}
  have ho : IsOpen S := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨U,W,a,b,c,d,e⟩ := generalized_tube_lemma hO hV ho
    (fun p hp => h _ hp.1 _ hp.2)
  exact ⟨U,W,a,b,c,d,fun x hx y hy => e (show (x,y) ∈ U ×ˢ W from ⟨hx,hy⟩)⟩

#print axioms XuGap.AmbientNet.even
#print axioms XuGap.AmbientNet.odd
#print axioms XuGap.apart_neighborhoods

end XuGap
