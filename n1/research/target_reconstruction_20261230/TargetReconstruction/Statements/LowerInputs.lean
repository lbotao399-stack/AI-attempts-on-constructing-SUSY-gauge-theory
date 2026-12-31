import TargetReconstruction.Statements.AlgebraFromLower
import TargetReconstruction.Statements.NullFromLower

/-!
# Inputs that ask the exact laws beside finitely many fields only (Steps 17, 23 (a), 26 (a), 27 (a), 29, 30 (b))

`LowerInputs` is `WordInputs` with the exact laws of the fields asked beside a finite-dimensional space `M` of labels. `WordInputs` asks for them beside *all* labels. The notes calculate them beside the lowest fields.

| `WordInputs` | `LowerInputs` | source of the new clause, for `M` = the fields of dimension at most `9/2` |
|---|---|---|
| `words.momentum` | `momentum : MomentumOn W M` | Older fields, Corollary 3 (a), (14) |
| `laws.algebra`, `laws.algebra_zero` | `algebra : AlgebraOn W M …` | Higher action, Theorem 3 (15), with Older fields (10), (14); Schedule symmetry, Theorem 2 (c) |
| `laws.conserved` | the same label, `NullOn W M` | Both deletions (7), carried over by Older fields (10): so in Schedule symmetry, Lemma 1 (a) |
| `laws.upper`, `laws.lower` | the same labels, `NullOn W M` | Supercharge algebra, Lemma 2 and §3, carried over in the same way |
| `variation.antisymmetric` | the same label, `NullOn W M` | Supercharge algebra, Theorem 2 (17), carried over in the same way |
| – | `M`, `finite`: a finite-dimensional space of labels | the lowest fields are finitely many |
| – | `approximated : Approximated W M` | Schedule generation, Theorem 2 (a). **This is the hard estimate**; it is one estimate for all these laws |

All other clauses are those of `WordInputs`, word for word (`words.limit` is now the clause `limit_words`).

* **It is an exchange, and no step is finished by it.** Seven clauses beside all labels are exchanged for the same laws beside finitely many labels and one estimate. None of the clauses is proved for the fields of the notes, and the notes are conditional on the packets that they cite.
* **Why `M` is finite-dimensional.** For `M = ⊤` the clause `approximated` is trivial and the others are the old clauses, so nothing would be exchanged. If `V` itself is finite-dimensional, `M = ⊤` is allowed; but `V` is the space of all local fields, and derivatives alone give infinitely many labels.
* **Three Ward clauses stay for all labels.** `flux.flux` says that the variation `δ v` *exists* for every label `v`; this is an estimate of its own (Schedule symmetry, Theorem 1 (2)), and it is not reduced here. `variation.spin` is the same for the turned label. It has a limit, position weights and a number `n`, so it is not
  of the form `NullOn`. `variation.mean` is about one field alone, for every label.
* **The vacuum energy.** `flux.vacuum` gives `e = 0`. A proof of `algebra` may use `e = 0`; the proof of the vacuum energy uses (17) of the algebra note (the class of the adjoint variation of the current, in the current multiplet), which is proved without `e = 0`, and must not use `AlgebraOn` with `e = 0`. The algebra
  note keeps the vacuum numbers `m` in its (23), (23a), (23b). This is also a small sign that (15) of Higher action does not need `e = 0`, since its proof starts from the same theorems; the question is open, and the author is asked. `AlgebraFromLower` does not use `e = 0`.

**No circle.** The clauses with `M` and `approximated` must be proved without smooth functions at points, the forward cone, rotations by other angles, `RightAngles`, and without the same laws for all labels. The order of the composition is: `words.momentum` from `momentum`; then the four null labels;
then the algebra, which uses `conserved`.

`RootFromLower` follows from `MomentumFromLower`, `NullFromLower`, `AlgebraFromLower` and `RootFromWords` (all proved); the composition is at the end of this file. This file has definitions and this composition only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- **`LabelLaws` without `algebra`, `algebra_zero`.** The clauses `conserved`, `upper`, `lower` are asked beside words of `M`, for the same labels; `derivative` and `w_ne` are unchanged. -/
structure LowerLaws {V : Type} [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) (M : Submodule ℂ V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) : Prop where
  derivative : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    HasDerivAt (fun t : ℝ => pointsOf W k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
      (pointsOf W k x (Function.update u i (d μ v))) 0
  conserved : ∀ α, NullOn W M (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))
  w_ne : w ≠ 0
  upper : ∀ α, NullOn W M (δ α (j (unit (.bilinear true))) - w • j (varied α))
  lower : ∀ α, NullOn W M (δ α (j (unit (.bilinear false))))

/-- **`VariationLaws` with `antisymmetric` beside words of `M`**, for the same label. The clauses `spin`, `mean` are unchanged. -/
structure LowerVariation {V : Type} [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (M : Submodule ℂ V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (R : Fin 4 → V) (n : Fin 4 → Fin 4 → V → ℂ) : Prop where
  antisymmetric : ∀ μ ν, NullOn W M (variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ - ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ))
  spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p => ((p - x i) ρ : ℂ) * pointsOf W (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
        ((p - x i) σ : ℂ) * pointsOf W (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (pointsOf W (k+1) x (Function.update u i (turnGenerator o ρ σ (u i))) + n ρ σ (u i) * pointsOf W k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)))
  mean : ∀ ρ σ v x, pointsOf W 1 x (fun _ => turnGenerator o ρ σ v) = 0

/-- **Inputs with the exact laws beside finitely many labels.** -/
structure LowerInputs where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  /-- The correlations of all labels in infinite volume, for words with disjoint supports. -/
  W : Word V → ℂ
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  p : ℕ → ℝ
  C : ℕ → Word V → ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  /-- The labels of the lowest fields. -/
  M : Submodule ℂ V
  finite : FiniteDimensional ℂ M
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit (pointsOf W) j c N a β Z
  periodic : PeriodicLaws o p C
  /-- The correlations converge as the period grows. -/
  limit_words : ∀ w, Disjoined w → Tendsto (fun i => C i w) atTop (𝓝 (W w))
  momentum : MomentumOn W M
  algebra : AlgebraOn W M d δ fun α => o.adjointVariation (δ α)
  /-- The hard estimate. -/
  approximated : Approximated W M
  variation : LowerVariation o W M j d δ z y R n
  labels : TargetLabels o o' j
  laws : LowerLaws W M j d δ z y w
  flux : UpperFluxLaws o (pointsOf W) j δ z y
  interaction : ShortDistance o (pointsOf W) j
attribute [instance] LowerInputs.group LowerInputs.module

/-- **The root from the laws beside finitely many labels.** -/
def RootFromLower : Prop := Nonempty LowerInputs → Paper.SuperYangMills

/-- The composition. It does not use `finite`. -/
theorem rootFromLower_of (hm : MomentumFromLower) (hn : NullFromLower) (ha : AlgebraFromLower) (hr : RootFromWords) : RootFromLower := by
  rintro ⟨X⟩
  have hw : WordLaws X.W X.C := ⟨X.limit_words, hm X.V X.o X.W X.p X.C X.periodic X.limit_words X.M X.momentum X.approximated⟩
  have null (v : X.V) (h : NullOn X.W X.M v) : IsNull (pointsOf X.W) v := (hn X.V X.o X.W X.p X.C X.periodic hw X.M X.approximated v h).2
  have con := fun α => null _ (X.laws.conserved α)
  have h := ha X.V X.o X.o' X.j X.W X.p X.C X.d X.δ X.z X.y X.periodic hw X.labels X.laws.derivative con X.flux.flux X.M X.algebra X.approximated
  exact hr ⟨{ X with
    words := hw
    variation := ⟨fun μ ν => null _ (X.variation.antisymmetric μ ν), X.variation.spin, X.variation.mean⟩
    laws := ⟨X.laws.derivative, con, X.laws.w_ne, fun α => null _ (X.laws.upper α), fun α => null _ (X.laws.lower α), h.algebra, h.algebra_zero⟩ }⟩

end
end TargetReconstruction
