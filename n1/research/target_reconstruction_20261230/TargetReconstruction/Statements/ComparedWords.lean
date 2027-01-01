import TargetReconstruction.Statements.Remaining

/-! # Step 5: the comparison for whole words in the half

`RawArray.WordComparison` is a weaker form of `RawArray.Comparison`, the clause `comparison` of `RemainingInputs`. The estimate itself stays open, and Step 5 is not finished by it. The list `RemainingInputs` is not changed here. The two closed statements at the end are proved in `Auxiliary/Words.lean`.

**What changes.**
1. `RawArray.Comparison` asks for one auxiliary field `Y t n r f` for each label and test function, and for the product of these fields as the auxiliary form of a word. Here each word in the half has one auxiliary observable `W t n w`. The proof of positivity uses only that this observable lies in the past.
   The notes give the weaker form. The averaging factors over the two sides of the plane, `D((θF)G) = (θ DF)(DG)` (`actual-Step05-analytic-buffer.md`, (1), packet 175). They do not say `D(FG) = D(F) D(G)` for two fields in the same half, where the draws, the contact terms and the scalar subtractions are common to both. The authors named this extra demand of the old clause themselves (#2579, item 3).
2. One depth `t` for each family of words and each `ε` is enough, in place of all large `t` with an error `r t` that tends to zero.

**What stays.** The comparison is asked for all large cutoffs `n` at the fixed `t`: every convergent subsequence of the cutoffs has to have a positive limit. The order is `t` first, then `n`. The bound may depend on the family; no uniformity in the words is asked.

**What a proof must not hide.** `β'`, `u`, `M`, `W` are choices. If one only asks that some choice exists, the statement may be no weaker than the positivity of the limit (this is also said of `Compared`). Its content is the comparison for the fields of the notes: `u = 2 s` with the heat time `s`, the additive mass `M = m/(1-m)` of the centred mass `m`, `|m| < 1`, and `W t n w` the average of the word over the draws of the first `N - t` steps, after the contact map of the mass. Three conditions on `W`:
* **Range of dependence.** The averages depend on neighbours. All of them have to lie inside the half, at both planes: time zero and the seam `±d/2`. So `t` has to be large, with a threshold that depends on the words.
* **The draws are integrated.** `W t n w` is a function of the finest links and gluinos alone, with bounded coefficients. With the draws left free it is not an observable of the auxiliary integral.
* **The constant of the contact map** (a multiple of the mass, for two gluinos at one site) belongs into `W`. `Z` has no label for the identity that could carry it.

The error of the comparison contains
* the start of the auxiliary flow, its fit to the physical trajectory, and the difference of the two normalized integrals at depth `t`;
* the difference between the literal word and the word at depth `t`, in the physical integral;
* the lower bound of the physical partition function, which is known for periods with bounded deficit only;
* the shift of the plane from `-a/2` to `0`, the reflected forward plaquette, and the commutation of `mix` with the adjoint.

This file has definitions only. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- **The comparison of Step 5 at the period `p m`, for whole words in the half.** `close` is **the estimate**; the other fields are choices. -/
structure RawArray.WordComparison (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ) where
  /-- The coupling, the length of the evolution and the mass of the auxiliary integral. -/
  β' : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  /-- The auxiliary observable of a word. -/
  W : ℕ → ∀ n, Word X.R → GaugeField (N m n * 2) → Grassmann (N m n)
  close : ∀ (k : ℕ) (w w' : Fin k → Word X.R), (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) →
      ∀ ε > 0, ∃ t, ∀ᶠ n in atTop, 0 ≤ u t n ∧ (∀ i, InPast (W t n (w i))) ∧
        ∀ θ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ → ∀ i j,
          ‖X.value c β m n (w' i ++ w j) - auxExpectation (β' t n) c (u t n) (M t n) (fun U => θ (W t n (w i) (mirrorLinks U)) * W t n (w j) U)‖ ≤ ε

/-- The old clause gives the new one, with the products of the auxiliary fields. Closed. -/
def WordsFromFields : Prop :=
  ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z) (m : ℕ),
    X.Comparison c β m → Nonempty (X.WordComparison c β m)

/-- **`ReflectionFromComparison` with the weaker clause**: the positivity of every limit of the cutoffs. Closed. -/
def ReflectionFromWords : Prop :=
  AuxiliaryPositive → ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z) (m : ℕ),
    IsCutoff c → 0 < p m → (∀ᶠ n in atTop, Even (N m n).val) → X.WordComparison c β m → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R), (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
        (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r

end
end TargetReconstruction
