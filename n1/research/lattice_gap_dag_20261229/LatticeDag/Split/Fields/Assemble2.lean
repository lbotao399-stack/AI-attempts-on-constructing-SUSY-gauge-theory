import LatticeDag.Split.Fields.Assemble
import LatticeDag.Split.Fields.Labels

/-!
# The smaller leaf about labels

`RotationLabels` and `ParityIsLattice` are replaced by `RotationsOnLabels`. So Theorem 2 (b) of Schedule symmetry, with the reflection in §9 (b), is two leaves: `WordRotationO` and this one.
-/

namespace LatticeDag.Split
open LatticeGap BoundsSplit FieldNodes Matrix GoT LatticeGap.Xi LatticeDag.Symmetry
open scoped ComplexConjugate

variable {P : Programme}

/-- **Leaf, core.** What the rotations do to labels beside `WordRotationO`, modulo labels whose field is 0. It is one theorem of the notes with `WordRotationO`, for the same `rot`; the
premises are the same (vacuum energy zero, `Energy.Choice P.tr` and `Energy.BoxFlux P n` in the root).
`full_turn`: the rotation by 2π is the parity of the lattice. `reflected`: the reflection in time turns the first factor of `Spin(4)` into the second one. The other rotations and the clause `null_rot`
of `Rotations` are proved (`rotations_of_labels`).
[OA overlap_schedule_symmetry_dec26.md, Theorem 2 (b), l.119-120: "There is a continuous representation `D` of `Spin(4)` on each `Q` with the generators `Σ`, `D(-1)=(-1)^b` on parity `b`", proof l.491-493;
§9 (b), l.612-619: "Put `D'(u)=θD(θuθ)θ⁻¹` ... So `D'=D`"]
It is not a consequence of `WordRotationO`: with an inner symmetry SU(2) one could take the rotation times the inner symmetry of `A`; the words stay invariant, and both clauses fail. -/
structure RotationsOnLabels (E : Euclid P) : Prop where
  full_turn : ∀ s V, lpar V - (E.o s).rot (-1, -1) V ∈ null (E.G s)
  reflected : ∀ s (A A' : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → A'.1 = A.1.map conj →
    ∀ V, (E.o s).star ((E.o s).rot (A, 1) V) - (E.o s).rot (1, A') ((E.o s).star V) ∈ null (E.G s)

/-- The new leaf asks for nothing new. -/
theorem rotationsOnLabels_of_old {E : Euclid P} (par : ParityIsLattice E) (l : RotationLabels E) : RotationsOnLabels E :=
  ⟨par, fun s A A' _ h V => l.star_rot s A 1 1 A' (by ext i j; simp [Matrix.one_apply, apply_ite]) h V⟩

/-- **`Rotations`** from the covariance of the functions and the leaf. The bounds are used only for the adjoint of a null label. -/
theorem rotations_of_labels {E : Euclid P} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : BoundsSplit.Leaves P.R z D) (hT : LatticeTranslation P.R)
    (hθ : ∀ V, D.θ 0 (lpar V) = lpar (D.θ 0 V)) (pt : PointFunctions P E) (adj : AdjointIsReflection E D) (co : ∀ s, Turns (E.G s) (E.o s)) (l : RotationsOnLabels E) :
    Rotations P E := fun s => by
  have nr := null_rot_of_turns (co s)
  have ns := null_star_of_par hA hT s (pt s) (adj s) (par_null nr (adj s) (l.full_turn s) hθ)
  exact ⟨co s, nr, star_rot_of_left nr ns (star_star_of_null hA (adj s) ns) (l.reflected s)⟩

end LatticeDag.Split

#print axioms LatticeDag.Split.rotationsOnLabels_of_old
#print axioms LatticeDag.Split.rotations_of_labels
