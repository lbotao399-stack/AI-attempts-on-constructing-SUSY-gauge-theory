import TargetReconstruction.Statements.EnergyFloor

/-!
# The energy clauses with real slopes of the bare coupling only

`FloorInputs` asks in the clause `coupling` that the bare coupling is holomorphic in `δ` on the whole complex disk, with one bound of its derivative there. `RealInputs` asks only for real numbers: on the real interval the bare coupling grows at least at a fixed rate (as before) and at most at a fixed rate.

**The idea and the 4.19 proof are Guo Shaoyang's** (#2558, `n1/research/overlap_real_slopes_20261231`). This file states the same step for the list of `Paper.Target`.

| clause | before (`FloorInputs`) | here (`RealInputs`) |
|---|---|---|
| `coupling` | `b` holomorphic on the complex disk of radius `R`, `‖b'‖ ≤ C` there, `C` common to all periods and cutoffs | gone |
| `rate` | `c (y - x) ≤ b y - b x` for real `x ≤ y` in the interval | the same, and `b y - b x ≤ D (y - x)` |
| `arrays` | the energies converge along the given cutoffs `c` | they need not; the array is asked along thinner cutoffs, on which they converge |
| all others | | word for word the same |

**What is asked, and what is not.** `rate` is an unproved ESTIMATE; its new half follows from the old `coupling` by the mean value inequality. `size` stays: the two partition functions, divided by `e^u`, still have to be holomorphic and bounded on the complex disk. The only proof of `size` that we know continues the bare coupling and the scalar `u` to complex `δ`. So for a reader of the notes the common bound of the derivative goes, not the continuation itself.

**The new list asks no more** (`RealAsksNoMore`). **It is not a renaming**: a bare coupling with an additional small and fast real oscillation has both real bounds, and no bound on the disk that is common to all cutoffs.

**A theorem in place of a clause.** #2558 needs that `Z_P / Z_A` is differentiable in the real bare coupling. For `Paper.Target` this is closed (`QuotientSmooth`): the bare coupling enters the finite integral only through `exp (β S(U))` with a bounded `S`. In the abstract `Model.GoodReal` it is the clause `smooth`.

**Why `arrays` changes.** Without the derivative on the disk the energies `en` at the cutoffs `c n` are bounded but need not converge, and a subsequence on which they do depends on `δ`. So
* `SelectionReal` gives no limit of the energies. It says that they are small: `|en| ≤ ε` for each late period and then all late cutoffs;
* `arrays` may first thin the cutoffs (`z`, before `δ`; the notes do the same when they fix the sequence of cutoffs in Vacuum energy §5), and then for given `δ` once more (`t`, as before). It returns the limits `e m` along the cutoffs that it uses. This asks for no estimate: the energies are bounded, so a subsequence always exists.
No statement for uncountably many subsequences at almost every `δ` is needed.

**No circle.** As in `EnergyFloor.lean`: a proof of `floor`, `rate`, `sign` or `arrays` must not use the selection, nor that the energy density is zero.

`RootFromReal` is conditional. This file has definitions only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

namespace Energy

/-- **The estimates with real slopes.** As `GoodFloor`, without `coupling`, with an upper bound in `rate`, and with `smooth`. -/
structure Model.GoodReal (X : Model) : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  space : X.lo + 4 * X.C₁ ≤ X.hi
  one : ∀ i, 1 ≤ X.V i
  volume : ∀ i, 81 * X.V i ≤ X.V (i + X.k)
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  floor : ∃ A : ℝ, ∀ i, ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ (X.FP (i * X.k) N y).re
  /-- The quotient of the two partition functions is differentiable in the real bare coupling. For `Partitions` a theorem. -/
  smooth : ∀ i N, ∀ x ∈ Ioo X.lo X.hi, DifferentiableAt ℝ (X.q i N) (X.b i N x).re
  rate : ∃ c > 0, ∃ D : ℝ, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y →
    c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re ∧ (X.b i N y).re - (X.b i N x).re ≤ D * (y - x)
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

/-- `Model.At` without the energy: the limits of `Z_A` and of the ratio at one coupling and one period along the cutoffs `c`. -/
structure Model.Seen (X : Model) (δ : ℝ) (i : ℕ) (c : ℕ → ℕ) (H r : ℝ) : Prop where
  pos : 0 < r
  vacuum : Tendsto (fun j => (X.F i (c j) δ).re) atTop (𝓝 (Real.exp (-(X.V i * H))))
  ratio : Tendsto (fun j => X.rat i (c j) δ) atTop (𝓝 r)

/-- **Closed: no lattice and no field.** As `SelectionFloor`, from `GoodReal`. The energies at the selected periods are small for late cutoffs; it is not said that they converge. In Lean 4.19 this is the route of #2558 (Guo Shaoyang). -/
def SelectionReal : Prop :=
  ∀ X : Model, X.GoodReal → ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict X.window,
    δ ∈ Ioo X.lo X.hi ∧ (∀ n, X.Seen δ (q n) c (H n δ) (r n δ) ∧ r n δ ≤ 1) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop, |X.en (q n) (c j) δ| ≤ ε) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (s n) δ ≤ B

/-- **Closed: a finite integral.** The quotient of the two partition functions of `Paper.Target` is differentiable in the real bare coupling. -/
def QuotientSmooth : Prop :=
  ∀ (N : ℕ+) (c : SU2 → ℝ), IsCutoff c → Differentiable ℝ fun β => partitionP N c β / partitionA N c β

/-- **The estimates that remain.** As `FloorEstimates`, without `coupling`, with an upper bound in `rate`. -/
structure Partitions.RealEstimates (P : Partitions) : Prop where
  R : 0 < P.R
  lo : 0 ≤ P.lo
  hi : P.hi ≤ P.R / 8
  C₁ : 0 < P.C₁
  space : P.lo + 4 * P.C₁ ≤ P.hi
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (P.F i N) (Metric.ball 0 P.R) ∧ DifferentiableOn ℂ (P.FP i N) (Metric.ball 0 P.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.F i N z‖ ≤ Real.exp (M * P.model.V i) ∧ ‖P.FP i N z‖ ≤ Real.exp (M * P.model.V i)
  twist : ∀ i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP i N δ).re ≤ (P.F i N δ).re + ε
  floor : ∃ A : ℝ, ∀ i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi, Real.exp (-(A * P.model.V (i * P.k))) ≤ (P.FP (i * P.k) N y).re
  /-- **ESTIMATE, not proved.** On the real interval the bare coupling grows at a rate between `c > 0` and `D`, common to all periods and cutoffs. No derivative and no complex coupling. -/
  rate : ∃ c > 0, ∃ D : ℝ, ∀ i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
    c * (y - x) ≤ (P.b i N y).re - (P.b i N x).re ∧ (P.b i N y).re - (P.b i N x).re ≤ D * (y - x)
  shift : ∀ i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b (i + P.k) N δ).re = (P.b i (N + P.K) δ').re
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c → ∀ H r e, P.model.At δ i c H r e → H ≤ K → -e ≤ ε
  weak : ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b i N δ).re) atTop atTop

end Energy

/-- `FloorInputs` with `RealEstimates` in place of `FloorEstimates`. In `arrays` the energies are not assumed to converge along `c`. The array is asked along thinner cutoffs `c ∘ z ∘ t`, where `z` does not depend on `δ`, and `e m` is the limit of the energies along them. -/
structure RealInputs (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop) where
  P : Energy.Partitions
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n i n).val
  estimates : P.RealEstimates
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
    ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ), (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
        (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
        ∃ a : ArrayCore P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n (q (s (v m))) (c (z (t n)))) (fun m n => (P.b (q (s (v m))) (c (z (t n))) δ).re) e, Q a

/-- **Closed: the new list asks no more than the old one**, for the same partition functions. -/
def RealAsksNoMore : Prop :=
  ∀ (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop) (I : FloorInputs Q),
    ∃ J : RealInputs Q, J.P = I.P

/-- **The root with real slopes of the bare coupling.** Conditional. -/
def RootFromReal : Prop := AuxiliaryPositive → Nonempty (RealInputs fun a => a.Products) → Paper.SuperYangMills

end
end TargetReconstruction
