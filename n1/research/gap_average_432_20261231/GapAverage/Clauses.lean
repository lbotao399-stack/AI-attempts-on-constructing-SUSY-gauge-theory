import GapAverage.Square.Root

/-!
# The inputs of the mass gap as clauses beside any inputs of the target

`AllAverageInputs` has the fields of `AverageInputs` and ten more for the mass gap. Here these ten are a structure of their own, `GapClauses`, about the data
`o G j d δ z y`. So every theorem that gives `AverageInputs` from other inputs with the same data also gives the mass gap, and the clauses do not have to be written again.

The texts of the clauses are those of `AllAverageInputs`, unchanged; the notes and the open leaves for them are listed there. No clause is proved here.
-/

noncomputable section
open Complex Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field)
open TargetReconstruction (IsNull unit Ops Points)
open GapFromTarget (CurrentCurl Names Frame Graded Named SuperYangMillsWithGap)

namespace GapAverage

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **What the mass gap needs beside the inputs of the target**, for the same labels `V`, operations `o`, `j`, `d`, `δ`, correlations `G` and numbers `z`, `y`. -/
structure GapClauses (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) where
  names : Names V
  graded : Graded o j d δ (fun α => o.adjointVariation (δ α)) names
  named : Named o G j names z y
  half : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → HalfT K
  trace_ne : ¬ IsNull G (∑ μ, names.Θ μ μ)
  expansion : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → Nonempty (K.ShortDistance 10 10)
  rank : ∀ n, FullRank o G (names.dim n)
  curl : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → CurrentCurl K
  rotation_trivial : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → RotationTrivial K
  ring : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → ∃ S : K.ShortDistance 6 6, K.RingRelation S
  condensate : ∃ x : Fin 2 → Space, x 1 3 < x 0 3 ∧ G 2 x (fun _ => j (unit (.bilinear true))) ≠ 0

/-- `AllAverageInputs` is `AverageInputs` with the clauses. -/
def GapClauses.toAll (X : TargetReconstruction.AverageInputs) (g : GapClauses X.o X.G X.j X.d X.δ X.z X.y) : AllAverageInputs :=
  { X with
    names := g.names
    graded := g.graded
    named := g.named
    half := g.half
    trace_ne := g.trace_ne
    expansion := g.expansion
    rank := g.rank
    curl := g.curl
    rotation_trivial := g.rotation_trivial
    ring := g.ring
    condensate := g.condensate }

/-- **The target with the mass gap**, from inputs of the target and the clauses for the same data. -/
theorem superYangMillsWithGap_of_clauses (X : TargetReconstruction.AverageInputs) (g : GapClauses X.o X.G X.j X.d X.δ X.z X.y) : SuperYangMillsWithGap :=
  gapFromAllAverage ⟨g.toAll X⟩

end GapAverage
