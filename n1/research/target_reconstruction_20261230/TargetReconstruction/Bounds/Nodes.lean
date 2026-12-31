import TargetReconstruction.Statements.LimitsFromBounds
import TargetReconstruction.Cutoff.Slot
import TargetReconstruction.Periodic.Nodes

/-!
# Limits from bounds: the nodes of the proof

`LimitsFromBounds` is reduced to six closed statements. `Compose.lean` proves that they give it, together with the chessboard estimate at a fixed period (`Periodic.wordNode`), which is proved.

* `DiagonalNode`: one subsequence for countably many systems of multilinear forms. It is used for the cutoffs (one system for each period) and for the periods (one system).
* `SupportNode`: countably many systems of supports are enough.
* `ArrayNode`: at a finite cutoff the values are multilinear, and continuous in each test function.
* `EnlargeNode`: labels with an action of all of `SL2 × SL2`, which are mapped onto the raw labels.
* `LawsNode`: with these labels the limits of the cutoffs satisfy `PeriodicLaws`.
* `WallNode`: from fields inside cells to all words with disjoint supports.

No node contains an estimate, and none uses the cone, rotations in infinite volume or a vacuum value.
-/

namespace TargetReconstruction.Bounds
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-! ## Words with fixed supports -/

section
variable {R : Type}

/-- The word with the labels `v` and the test functions `g`. -/
def word {k : ℕ} (v : Fin k → R) (g : Fin k → Test) : Word R := List.ofFn fun j => (v j, g j)

/-- The supports of the test functions lie in the sets `K`. -/
def Fits {k : ℕ} (K : Fin k → Set Space) (g : Fin k → Test) : Prop := ∀ j, tsupport (g j) ⊆ K j

/-- Compact sets at a positive distance from each other on the torus of period `d`; the condition of `Apart`. -/
def OnTorus (d : ℝ) (k : ℕ) (K : Fin k → Set Space) : Prop :=
  (∀ j, IsCompact (K j)) ∧ ∃ ε > 0, ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, ∀ n : Fin 4 → ℤ, ε ≤ ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖

/-- Compact sets that are disjoint. -/
def InSpace (k : ℕ) (K : Fin k → Set Space) : Prop := (∀ j, IsCompact (K j)) ∧ ∀ i j, i < j → Disjoint (K i) (K j)

/-- Countably many of the systems `K` with the property `G` contain all others. -/
def Countably (G : ∀ k, (Fin k → Set Space) → Prop) : Prop :=
  ∀ k, ∃ C : Set (Fin k → Set Space), C.Countable ∧ (∀ K ∈ C, G k K) ∧ ∀ K, G k K → ∃ K' ∈ C, ∀ j, K j ⊆ K' j

variable [AddCommGroup R] [Module ℂ R]

/-- For supports in `K`, the values `T` are linear in each label and in each test function, and continuous in each test function. -/
structure Multi (T : Word R → ℂ) {k : ℕ} (K : Fin k → Set Space) : Prop where
  label : ∀ (v : Fin k → R) g, Fits K g → ∀ j (z : ℂ) x y,
    T (word (Function.update v j (z • x + y)) g) = z * T (word (Function.update v j x) g) + T (word (Function.update v j y) g)
  test : ∀ (v : Fin k → R) g, Fits K g → ∀ j (z : ℂ) (f f' : Test), tsupport f ⊆ K j → tsupport f' ⊆ K j →
    T (word v (Function.update g j (z • f + f'))) = z * T (word v (Function.update g j f)) + T (word v (Function.update g j f'))
  continuous : ∀ (v : Fin k → R) g, Fits K g → ∀ j, Continuous fun f : {f : Test // tsupport f ⊆ K j} => T (word v (Function.update g j f.1))

end

/-- **One subsequence for all words** (Baire, and a diagonal sequence). There are countably many systems `T i`, and countably many labels and supports are enough in each. The bound is asked for each word alone. The limits are multilinear and continuous again. -/
def DiagonalNode : Prop :=
  ∀ (ι : Type) [Countable ι] (R : Type) [AddCommGroup R] [Module ℂ R] (T : ι → ℕ → Word R → ℂ) (G : ι → ∀ k, (Fin k → Set Space) → Prop),
    (∃ b : ℕ → R, Submodule.span ℂ (Set.range b) = ⊤) → (∀ i, Countably (G i)) → (∀ i k K, G i k K → ∀ j, IsCompact (K j)) →
    (∀ i k K, G i k K → ∀ᶠ n in atTop, Multi (T i n) K) → (∀ i k K, G i k K → ∀ (v : Fin k → R) g, Fits K g → ∃ B : ℝ, ∀ᶠ n in atTop, ‖T i n (word v g)‖ ≤ B) →
      ∃ (φ : ℕ → ℕ) (S : ι → Word R → ℂ), StrictMono φ ∧
        ∀ i k K, G i k K → Multi (S i) K ∧ ∀ (v : Fin k → R) g, Fits K g → Tendsto (fun n => T i (φ n) (word v g)) atTop (𝓝 (S i (word v g)))

/-- **Countably many supports are enough**: finite unions of closed balls with rational data. And disjoint compact sets are at a positive distance on all long tori. -/
def SupportNode : Prop :=
  (∀ d > 0, Countably (OnTorus d)) ∧ Countably InSpace ∧ ∀ k K, InSpace k K → ∀ᶠ d in atTop, OnTorus d k K

/-! ## The lattice -/

/-- **Finite cutoffs.** A value is a finite sum over the sites, and the expectation value of the target is linear. -/
def ArrayNode : Prop :=
  ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z), IsCutoff c → (∀ m, 0 < p m) →
    ∀ m n k (K : Fin k → Set Space), Multi (X.value c β m n) K

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- The labels `V` with the operations `o` cover the raw labels: `ev` commutes with the right angles and the adjoint. -/
structure Covers (X : RawArray p N Z) {V : Type} [AddCommGroup V] [Module ℂ V] (o : Ops V) (ev : V →ₗ[ℂ] X.R) : Prop where
  onto : Function.Surjective ev
  rot : ∀ A B : SL2, RightAngle A B → ∀ v, ev (o.rot (A,B) v) = X.turn (A,B) • ev v
  star : ∀ v, ev (o.star v) = X.θ • ev v
  star_star : ∀ v, o.star (o.star v) = v
  star_rot : ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, o.star (o.rot (A,B) v) = o.rot (A',B') (o.star v)

/-- **Labels for all of `SL2 × SL2`.** `V` consists of the polynomial maps `f : SL2 × SL2 → R` with `f (h g) = turn h • f g` for right angles `h`. The rotations act by right translation, `(star f) (A,B) = θ • f (conj B, conj A)`, and `ev f = f 1`. -/
def EnlargeNode : Prop :=
  ∀ (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (o : Ops V) (ev : V →ₗ[ℂ] X.R), Covers X o ev

/-- **The laws at the periods**, for the labels of `EnlargeNode`. -/
def LawsNode : Prop :=
  ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z) (φ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ),
    IsCutoff c → (∀ m, 0 < p m) → (∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) → Tendsto p atTop atTop → (∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ) →
    StrictMono φ → X.CutoffLimit c β φ S → X.Laws S →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (ev : V →ₗ[ℂ] X.R), Covers X o ev → PeriodicLaws o p fun m w => S m (w.map fun e => (ev e.1, e.2))

/-! ## The periods -/

/-- **All words with disjoint supports**, from fields inside cells. The test functions are cut into small pieces, and each word of pieces is moved so that no support meets a wall. -/
def WallNode : Prop :=
  Periodic.SplitNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S →
    ∀ ℓ > 0, Periodic.CellBound ℓ S → ∀ w, Disjoined w → ∃ B : ℝ, ∀ᶠ m in atTop, ‖S m w‖ ≤ B

end
end TargetReconstruction.Bounds
