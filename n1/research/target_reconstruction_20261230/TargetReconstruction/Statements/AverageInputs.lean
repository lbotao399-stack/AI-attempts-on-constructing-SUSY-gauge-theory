import TargetReconstruction.Statements.FluxInputs

/-!
# Inputs that speak about the average only: statements

In `FluxInputs` the clause `interaction` (Step 22) is about theories in real time and about almost every sector. All other clauses are about the Euclidean correlations `G` of the average and about the lattice. `AverageInputs` has the clause
`ShortDistance` in its place, which is about `G` only. It also asks for less in `vacuum`.

**The argument for `InteractionFromAverage`.** Let `X s` be the value of a word `w` in the sector `s`. The mean of `X` over the sectors is the value of `w` in `G`. In each sector let `K` be the vector that the Euclidean word `w` creates from the vacuum `Ω`, after a
translation into the past. The value of the word with its reflection, at a distance, is `⟪K, exp(-t H) K⟫`, and this is at least `|⟪Ω,K⟫|² = |X s|²`. So the mean of `|X|²` is at most the value of the doubled word in `G`. If the words `w n` settle at `a`
(`Settles`), the mean of `|X n - a|²` tends to zero, and a subsequence of `X n` converges to `a` in almost every sector.

* The bilinear. This gives the limit of the two-point function with its factor `r⁻² log² r`. The product of the two one-point functions is not a correlation of `G`, and no estimate of it is an input: the test functions `f' n` have integral `r⁴ ∫ f`, and in a sector
  the one-point functions are bounded on compact sets, so with the factor the product is `O(r⁶ log² r)`.
* The four-point function. It settles at `a` and the six two-point functions at `b i k`. If `a` is not the sum over the pairings of `b`, then for large `n` the four-point function of the sector is not either.

This file has definitions only.
-/

namespace TargetReconstruction
open Complex MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Values that are the same in almost every sector -/

/-- `m` is the product of `w` with its own reflection, at times that decrease from left to right. The distance of the two factors is free. -/
def Doubled (o : Ops V) (w m : Word V) : Prop :=
  ∃ (w' u : Word V) (t : ℝ), Reflected o w w' ∧ Earlier t w' u ∧ m = u ++ w ∧ Decreasing m

/-- **The values of the words `w n` settle at `a`**: they tend to `a`, and the correlation of `w n` with its own reflection, at a distance that may depend on `n`, is at most `|a|²` in the limit.

In Step 22 the distance is `T r n`. The correlation tends to a free one for each fixed `T`, and this tends to `|a|²` for `T → ∞`. That is a special case. -/
structure Settles (o : Ops V) (G : Points V) (w : ℕ → Word V) (a : ℂ) : Prop where
  mean : Tendsto (fun n => value G (w n)) atTop (𝓝 a)
  square : ∀ ε > 0, ∀ᶠ n in atTop, ∃ m, Doubled o (w n) m ∧ (value G m).re ≤ ‖a‖ ^ 2 + ε

/-- **Interaction at short distance, for the average** (Step 22, *open*; the notes have `mean` for two-point functions). The limits `c`, `a`, `b` need not be computed. Only `c ≠ 0` and `a ≠ …` are used. In the free theory both hold. -/
structure ShortDistance (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) : Prop where
  /-- For one test function `g` and its reflection `f` the two-point function of the bilinear and its adjoint, with the factor `r⁻² log² r`, settles at a number that is not zero. The square is a four-point function of the bilinears. -/
  bilinear : ∃ (r : ℕ → ℝ) (f g : Test) (f' g' : ℕ → Test) (c : ℂ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ Separated f g ∧ (∀ x, f (flip x) = conj (g x)) ∧ ∫ x, g x ≠ 0 ∧
    (∀ n x, f' n (r n • x) = f x) ∧ (∀ n x, g' n (r n • x) = g x) ∧ c ≠ 0 ∧
    Settles o G (fun n => [((((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) • j (unit (.bilinear false)), f' n), (j (unit (.bilinear true)), g' n)]) c
  /-- For one sequence of four fields `F λ` the four-point function and its six two-point functions settle, and the limits do not satisfy the rule of the pairings. The fields may be linear combinations that depend on `n`, so they contain all
  normalizations: powers of `r n` and of its logarithm, and matrices. The squares are an eight-point function and six four-point functions. -/
  wick : ∃ (v : ℕ → Fin 4 → Field → ℂ) (f : ℕ → Fin 4 → Test) (a : ℂ) (b : Fin 4 → Fin 4 → ℂ), (∀ n i l, v n i l ≠ 0 → l.fermionic) ∧ (∀ n i k, i < k → Separated (f n i) (f n k)) ∧
    Settles o G (fun n => List.ofFn fun i => (j (v n i), f n i)) a ∧ (∀ i k, i < k → Settles o G (fun n => [(j (v n i), f n i), (j (v n k), f n k)]) (b i k)) ∧
    a ≠ b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

/-! ## The sectors -/

/-- `LogarithmicTwoPoint` for one pair of test functions, `f` the reflection of `g`. This is less than `LogarithmicTwoPoint`, which has a limit for all pairs. It excludes all powers `s ^ d`: for `d ≤ 2` the limit with the power is zero for this pair, and since
`∫ g ≠ 0` for all pairs; for `d > 2` there is no limit for this pair. -/
def LogarithmicPair (T : QuantumTheory) : Prop :=
  ∃ (r : ℕ → ℝ) (f g : Test) (f' g' : ℕ → Test) (c : ℂ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ Separated f g ∧ (∀ x, f (flip x) = conj (g x)) ∧ ∫ x, g x ≠ 0 ∧
    (∀ n x, f' n (r n • x) = f x) ∧ (∀ n x, g' n (r n • x) = g x) ∧ c ≠ 0 ∧
    Tendsto (fun n => (((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) * euclideanTwoPoint T (f' n) (g' n)) atTop (𝓝 c)

/-- **Interaction from one pair.** As `InteractionFromEuclidean`, with the weaker hypothesis. -/
def InteractionFromPair : Prop :=
  ∀ T : QuantumTheory, IsWightman T → LogarithmicPair T → WickDefect T → Interacting T

/-- **Interaction from the average.** Two estimates for `G` at short distance give the two Euclidean facts in almost every sector, for every decomposition. -/
def InteractionFromAverage : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (T : Theory V) (hT : Wightman o T), Continues T G → ShortDistance o G j →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, LogarithmicPair ((F s).seen j) ∧ WickDefect ((F s).seen j)

/-! ## The vacuum energy density -/

/-- `FluxLaws` with one inequality in place of `vacuum`. -/
structure UpperFluxLaws (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) : Prop where
  /-- As in `FluxLaws` (Step 27 (a), *paper*). -/
  flux : ∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i,
    Tendsto (fun r => boxFlux G (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u) (𝓝[>] 0)
      (𝓝 (G k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))
  /-- The vacuum energy density is not positive: the second half of Step 30 (a), from the comparison of the partition functions (*paper*). The sum over `α` is four times the density. The first half, that each term is real and not negative, follows from the
  positivity of the norms (`UpperVacuum`). -/
  vacuum : ∑ α, (G 1 0 (fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α)))))).re ≤ 0

/-- The inequality is enough. -/
def UpperVacuum : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ),
    Euclidean o G → TargetLabels o o' j → LabelLaws G j d δ δstar z y w → UpperFluxLaws o G j δ z y → FluxLaws o G j δ z y

/-! ## The inputs -/

/-- **Inputs for the average.** The fields are those of `FluxInputs`, with `ShortDistance` in place of `interaction` and `UpperFluxLaws` in place of `FluxLaws`. Each one is a statement about the lattice, the correlations `G` and the labels. No theory in real time and no sector occurs. -/
structure AverageInputs where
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
  G : Points V
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit G j c N a β Z
  euclidean : Euclidean o G
  labels : TargetLabels o o' j
  laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o G j δ z y
  interaction : ShortDistance o G j
attribute [instance] AverageInputs.group AverageInputs.module

/-- **The root for the average.** -/
def RootFromAverage : Prop := Nonempty AverageInputs → Paper.SuperYangMills

end
end TargetReconstruction
