import LatticeDag.SectorNodes

/-!
# Nodes for `CentralMeasure`

`Fix` is the space of the vectors that are invariant under translations, and `P` the projection on it. For a local operator `A` the compression `P A P` is
bounded on `Fix`. The mean of `U(x)` over large boxes at spacelike distance tends to `P` (`MeanErgodic`), and local operators at such a distance commute up
to a sign (`FarCommute`). So the compressions commute. They have a joint spectral measure (`SpectralMeasure`). A projection `p` on `Fix` that commutes with
the compressions extends to the whole space by `A Ω ↦ A p Ω` (`LiftExists`, `LiftLaws`).
Source: Schedule sectors, Theorem 2 (a), (b) and §4, (12). Gelfand's theorem replaces the bicommutant.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon

/-- The vectors that are invariant under translations. -/
def Fix {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) : Submodule ℂ H where
  carrier := {v | ∀ x, U.trans x v = v}
  zero_mem' := fun x => map_zero _
  add_mem' := fun a b x => by rw [map_add, a x, b x]
  smul_mem' := fun c v h x => by rw [map_smul, h x]

/-- A box of volume one. Its multiples `R • y` are at spacelike distance from each bounded set for large `R`. -/
def farBox : Set E4 := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 3 ≤ y 1 ∧ y 1 ≤ 4 ∧ 0 ≤ y 2 ∧ y 2 ≤ 1 ∧ 0 ≤ y 3 ∧ y 3 ≤ 1}

/-- No fields. The means of the translations over large boxes tend to the projection on the invariant vectors. -/
def MeanErgodic : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H),
    ∃ P : H →L[ℂ] H, (∀ v, P v ∈ Fix U) ∧ (∀ v ∈ Fix U, P v = v) ∧ (∀ v w, ⟪w, P v⟫_ℂ = ⟪P w, v⟫_ℂ) ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ v, Tendsto (fun R : ℝ => ∫ y in farBox, U.trans ((s * R) • y) v) atTop (𝓝 (P v))

/-- The algebra of the fields that are smeared with functions of compact support. -/
def Alg (T : Theory) : Subalgebra ℂ (Module.End ℂ T.U.smooth) :=
  Algebra.adjoin ℂ {A | ∃ V, ∃ h : Test, HasCompactSupport h ∧ A = T.field V h}

/-- Simple facts on the algebra. -/
structure AlgFacts (T : Theory) : Prop where
  adj : ∀ A ∈ Alg T, ∃ A' ∈ Alg T, ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = ⟪(A' w : T.H), (v : T.H)⟫_ℂ
  bound : ∀ A ∈ Alg T, ∃ C : ℝ, ∀ v : T.U.smooth, (v : T.H) ∈ Fix T.U → ‖(A v : T.H)‖ ≤ C * ‖(v : T.H)‖
  trans : ∀ A ∈ Alg T, ∀ x, ∃ B ∈ Alg T, ∀ v : T.U.smooth, T.U.trans x (A v) = (B ⟨T.U.trans x v, PoincareRep.trans_mem v.2 x⟩ : T.H)
  dense : ∀ v (k : ℕ), ∀ s > 0, ∃ A ∈ Alg T, ‖(T.U.energy k (v - A T.Ω) : T.H)‖ < s
  countable : ∃ A : ℕ → Module.End ℂ T.U.smooth, (∀ n, A n ∈ Alg T) ∧ DenseRange fun n => (A n T.Ω : T.H)

def AlgLaws : Prop := ∀ T : Theory, LabelSpaces T → Fields T → AlgFacts T

/-- Even and odd local operators commute or anticommute at large spacelike distance. Stated on invariant vectors. -/
def FarCommute : Prop :=
  ∀ T : Theory, Fields T → Locality T → ∃ G : Fin 2 → Set (Module.End ℂ T.U.smooth),
    (∀ i, G i ⊆ Alg T) ∧ (∀ A ∈ Alg T, ∃ a ∈ G 0, ∃ b ∈ G 1, A = a + b) ∧
    ∀ i j, ∀ A ∈ G i, ∀ B ∈ G j, ∀ᶠ R : ℝ in atTop, ∀ y ∈ farBox, ∀ v w : T.U.smooth, (v : T.H) ∈ Fix T.U → (w : T.H) ∈ Fix T.U →
      ⟪(w : T.H), (A ⟨T.U.trans (R • y) (B v), PoincareRep.trans_mem (B v).2 _⟩ : T.H)⟫_ℂ =
        (if i = 1 ∧ j = 1 then -1 else 1) * ⟪(w : T.H), (B ⟨T.U.trans (-(R • y)) (A v), PoincareRep.trans_mem (A v).2 _⟩ : T.H)⟫_ℂ

/-- No fields. Commuting normal operators with a cyclic vector have a joint spectral measure, and the vector is cyclic for it. Proof: the closed algebra is
`C(X)` by Gelfand, `X` is compact and metrizable, `f ↦ ⟪Ω, f Ω⟫` is a measure by Riesz, and the space is `L²(X)`. An operator that commutes with `C(X)` is
the multiplication with a function. -/
def SpectralMeasure : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (Ω : K) (c : ℕ → K →L[ℂ] K), ‖Ω‖ = 1 →
    (∀ n m, c n * c m = c m * c n) → (∀ n m, ContinuousLinearMap.adjoint (c n) * c m = c m * ContinuousLinearMap.adjoint (c n)) →
    Dense (Submodule.span ℂ (Set.range fun n => c n Ω) : Set K) →
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (_ : StandardBorelSpace Λ) (μ : Measure Λ) (p : Set Λ → K →L[ℂ] K), IsProbabilityMeasure μ ∧
      (∀ E, MeasurableSet E → ∀ v w, ⟪w, p E v⟫_ℂ = ⟪p E w, v⟫_ℂ) ∧
      (∀ E E', MeasurableSet E → MeasurableSet E' → ∀ v, p E (p E' v) = p (E ∩ E') v) ∧ (∀ v, p Set.univ v = v) ∧
      (∀ E : ℕ → Set Λ, (∀ n, MeasurableSet (E n)) → Pairwise (Function.onFun Disjoint E) → ∀ v, HasSum (fun n => p (E n) v) (p (⋃ n, E n) v)) ∧
      (∀ E, MeasurableSet E → ⟪Ω, p E Ω⟫_ℂ = ((μ E).toReal : ℂ)) ∧
      (∀ E, MeasurableSet E → ∀ b : K →L[ℂ] K, (∀ n, b * c n = c n * b) →
        (∀ n, b * ContinuousLinearMap.adjoint (c n) = ContinuousLinearMap.adjoint (c n) * b) → b * p E = p E * b) ∧
      Dense (Submodule.span ℂ {w | ∃ E, MeasurableSet E ∧ w = p E Ω} : Set K)

/-- `p` is a projection on invariant vectors that commutes with the compressions. -/
structure Central0 (T : Theory) (p : T.H →L[ℂ] T.H) : Prop where
  symm : ∀ v w, ⟪w, p v⟫_ℂ = ⟪p w, v⟫_ℂ
  idem : ∀ v, p (p v) = p v
  mem : ∀ v, p v ∈ Fix T.U
  comm : ∀ A ∈ Alg T, ∀ v w v' w' : T.U.smooth, (v : T.H) ∈ Fix T.U → (w : T.H) ∈ Fix T.U → (v' : T.H) = p v → (w' : T.H) = p w →
    ⟪(w : T.H), (A v' : T.H)⟫_ℂ = ⟪(w' : T.H), (A v : T.H)⟫_ℂ

/-- `Z` is the extension of `p` by the local operators. -/
def IsLift (T : Theory) (p Z : T.H →L[ℂ] T.H) : Prop :=
  ∀ A ∈ Alg T, ∀ w : T.U.smooth, (w : T.H) = p T.Ω → Z (A T.Ω) = A w

/-- `‖A p Ω‖ ≤ ‖A Ω‖`, because `P A* A P` is positive and commutes with `p`. -/
def LiftExists : Prop :=
  ∀ T : Theory, LabelSpaces T → Fields T → AlgFacts T → ∀ p, Central0 T p → ∃ Z, IsLift T p Z ∧ ∀ v, ‖Z v‖ ≤ ‖v‖

/-- The extension commutes with translations and fields. -/
def LiftLaws : Prop :=
  ∀ T : Theory, LabelSpaces T → Fields T → AlgFacts T → ∀ p Z, Central0 T p → IsLift T p Z →
    (∀ v w, ⟪w, Z v⟫_ℂ = ⟪Z w, v⟫_ℂ) ∧ (∀ x v, Z (T.U.trans x v) = T.U.trans x (Z v)) ∧
    (∀ V h (v w : T.U.smooth), (w : T.H) = Z v → (T.field V h w : T.H) = Z (T.field V h v)) ∧ ∀ v ∈ Fix T.U, Z v = p v

end Recon
