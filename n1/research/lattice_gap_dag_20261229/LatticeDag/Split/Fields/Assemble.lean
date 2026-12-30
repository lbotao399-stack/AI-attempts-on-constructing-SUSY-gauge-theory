import LatticeDag.Split.Fields.Glue3
import LatticeDag.Split.Fields.Far
import LatticeDag.Split.Fields.PLocal
import LatticeDag.Root

/-!
# The present leaves of the group from the new ones, in the setting of `Root.lean`

This checks that the order of the derivations is not circular: first the words, then the bounds, then translations and reflection positivity.
-/

namespace LatticeDag.Split
open LatticeGap BoundsSplit FieldNodes Matrix GoT LatticeGap.Xi
open scoped ComplexConjugate

variable {P : Programme}

/-- Not a leaf: it follows from `RotationsOnLabels` (Assemble2.lean). The clauses of `Rotations` about labels alone: the rotations keep the labels whose field is zero, and they fit to the adjoint. The covariance of the functions is not a part;
`fields_of_rotation` proves it from `WordRotationO` and `OrderedKernel`. Premises in the root as for `Rotations`.
[OA overlap_schedule_symmetry_dec26.md, Theorem 1 (the generators are unique on the labels modulo the null labels), Theorem 2 (b), l.119-120: "There is a continuous representation
`D` of `Spin(4)` on each `Q`", for `null_rot`; §9 (b), l.610-619, "So `D'=D`", for `star_rot`; Proposition 1 there chooses the couplings with vacuum energy zero] -/
structure RotationLabels (E : Euclid P) : Prop where
  null_rot : ∀ s g, ∀ V ∈ null (E.G s), (E.o s).rot g V ∈ null (E.G s)
  star_rot : ∀ s (A B A' B' : SL2), A'.1 = B.1.map conj → B'.1 = A.1.map conj →
    ∀ V, (E.o s).star ((E.o s).rot (A, B) V) - (E.o s).rot (A', B') ((E.o s).star V) ∈ null (E.G s)

/-- **Leaf, core.** The clause `der` of `Xi.PeriodicLocal`, same text and premises: beside separated words of P the label `der μ V` is the derivative of the field.
[MG gap_periodic_functional_dec27.md §1, assertion 2, l.80-82, with OA overlap_schedule_symmetry_dec26.md §1] -/
def PeriodicDerivative (X : Xi.Auxiliary P) (E : Euclid P) : Prop :=
  Xi.SeparatedWords P E → Derivatives P E → Xi.MassZero X → Xi.NullInP X → ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Xi.Converges X s q e →
    ∀ (l₁ l₂ : Xi.Word Label) (V : Label) (μ : Fin 4) (f : GoT.Test), Xi.SepP X.d (Xi.tests (l₁ ++ (V, f) :: l₂)) →
      Xi.Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ ((E.o s).der μ V, f) :: l₂) +
        X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, Xi.partialT μ f) :: l₂)

end LatticeDag.Split
