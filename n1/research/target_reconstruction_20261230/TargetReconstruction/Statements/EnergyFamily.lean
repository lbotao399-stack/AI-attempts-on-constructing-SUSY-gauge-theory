import TargetReconstruction.Statements.EnergyReal

/-!
# The energy clauses for a family of schedules

`RealInputs` reads one lattice in two ways within ONE schedule: the box `i + k` at depth `N` is the box `i` at depth `N + K` (`same`), at a nearby coupling (`shift`). If the box `i` at depth `N` has `3^i n₀ M N` sites per side, this says `M (N + K) = 3^k M N` for every `N`. So the ratio of `K` successive steps is constant, and a schedule whose ratios grow is excluded.

Here the second reading belongs to ANOTHER schedule. There is a sequence of schedules `l = 0, 1, 2, …`. Schedule `l` is schedule `0` with `l K` further steps of the first ratio at the coarse end. One step goes from `(l, i + k, N)` to `(l + 1, i, N + K)`. Only schedule `0` is the one of the theory.

**Source.** `proofs/matter/energy.md` and `limits.md` §3 of #2574: Lemma 1.1, Corollary 1.2, Theorem 4.1, with their `m = l K`. It is a paper argument, conditional on (J'). The clauses about `Z_P`: the bounds for the periodic gluino are in `overlap_color_seams_dec30.md` for a constant ratio, their form for growing ratios is under review.

| clause | in `l` | why |
|---|---|---|
| `R lo hi C₁ k K`, periods | the same for all `l` | one interval and one volume along the whole chain |
| `size`, `rate`, `floor` | constants the same for all `l` | the number of steps that the proof needs for an accuracy `ε` depends on these constants |
| `twist`, `sign` | for each `l` separately; how late `i` and `N` must be may depend on `l` | for given `ε` the chain has a fixed finite number of steps |
| `same`, `shift` | from `l` to `l + 1` | the only clauses that compare two schedules |
| `sites`, `weak`, `even`, `arrays` | `l = 0` only | the other schedules are only used for the vacuum energy |

**What is asked, and what is not.** `size`, `twist`, `floor`, `rate`, `shift`, `sign`, `weak`, `arrays` are unproved ESTIMATES, as before, now for all `l`. No physical input goes.
**It asks no more than before** (`FamilyAsksNoMore`): one schedule with a constant ratio is the family that does not depend on `l`.
**It is not a renaming**: the family above with growing ratios is admitted by `same`, and no single schedule of it satisfies the old `same`.

**No circle.** As in `EnergyReal.lean`: a proof of `floor`, `rate`, `sign` or `arrays`, for any `l`, must not use the selection, nor that the energy density is zero.

`RootFromFamily` is conditional. This file has definitions only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

namespace Energy

/-- `Model` for a sequence of schedules. The first argument of the functions is the schedule `l`, then the period `i`, then the depth `N`. Interval, shifts and volumes are common. -/
structure Family where
  (R lo hi C₁ : ℝ)
  (k K : ℕ)
  V : ℕ → ℝ
  F : ℕ → ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℕ → ℂ → ℂ
  b : ℕ → ℕ → ℕ → ℂ → ℂ
  q : ℕ → ℕ → ℕ → ℝ → ℝ

/-- One schedule of the family. -/
def Family.slice (X : Family) (l : ℕ) : Model where
  R := X.R
  lo := X.lo
  hi := X.hi
  C₁ := X.C₁
  k := X.k
  K := X.K
  V := X.V
  F := X.F l
  FP := X.FP l
  b := X.b l
  q := X.q l

/-- **`Model.GoodReal` for a family.** Word for word the same for each schedule, except `same` and `shift`. -/
structure Family.Good (X : Family) : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  space : X.lo + 4 * X.C₁ ≤ X.hi
  one : ∀ i, 1 ≤ X.V i
  volume : ∀ i, 81 * X.V i ≤ X.V (i + X.k)
  /-- `M` does not depend on the schedule. -/
  size : ∃ M : ℝ, ∀ l i N, DifferentiableOn ℂ (X.F l i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP l i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F l i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP l i N z‖ ≤ Real.exp (M * X.V i)
  real : ∀ l i N, ∀ δ ∈ Icc X.lo X.hi,
    (X.F l i N δ).im = 0 ∧ 0 < (X.F l i N δ).re ∧ (X.FP l i N δ).im = 0 ∧ 0 ≤ (X.FP l i N δ).re ∧ (X.b l i N δ).im = 0
  ratio : ∀ l i N, ∀ δ ∈ Icc X.lo X.hi, (X.slice l).rat i N δ = (X.FP l i N δ).re / (X.F l i N δ).re
  twist : ∀ l i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP l i N δ).re ≤ (X.F l i N δ).re + ε
  /-- `A` does not depend on the schedule. How late `N` must be may depend on it. -/
  floor : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ (X.FP l (i * X.k) N y).re
  smooth : ∀ l i N, ∀ x ∈ Ioo X.lo X.hi, DifferentiableAt ℝ (X.q l i N) (X.b l i N x).re
  /-- `c` and `D` do not depend on the schedule. -/
  rate : ∃ c > 0, ∃ D : ℝ, ∀ l i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y →
    c * (y - x) ≤ (X.b l i N y).re - (X.b l i N x).re ∧ (X.b l i N y).re - (X.b l i N x).re ≤ D * (y - x)
  /-- One lattice, read in the schedule `l` and in the schedule `l + 1`. -/
  same : ∀ l i N, X.q l (i + X.k) N = X.q (l + 1) i (N + X.K)
  shift : ∀ l i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b l (i + X.k) N δ).re = (X.b (l + 1) i (N + X.K) δ').re
  /-- For each schedule separately: how late `i` must be may depend on `l`. -/
  sign : ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, (X.slice l).At δ i c H r e → H ≤ K → -e ≤ ε

/-- **Closed: no lattice and no field.** The conclusion is that of `SelectionReal`, for the schedule `0`. -/
def SelectionFamily : Prop :=
  ∀ X : Family, X.Good → ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict (X.slice 0).window,
    δ ∈ Ioo X.lo X.hi ∧ (∀ n, (X.slice 0).Seen δ (q n) c (H n δ) (r n δ) ∧ r n δ ≤ 1) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop, |(X.slice 0).en (q n) (c j) δ| ≤ ε) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (s n) δ ≤ B

/-- **`Partitions` for a sequence of schedules.** The periods, the cutoff function, the interval and the shifts are common. The box `i` of the schedule `l` at the depth `N` has `n l i N` sites per side, coupling `b l i N`, scalar `u l i N`. -/
structure Schedules where
  c : SU2 → ℝ
  p : ℕ → ℝ
  n : ℕ → ℕ → ℕ → ℕ+
  (R lo hi C₁ : ℝ)
  (k K : ℕ)
  b : ℕ → ℕ → ℕ → ℂ → ℂ
  u : ℕ → ℕ → ℕ → ℝ → ℝ
  F : ℕ → ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℕ → ℂ → ℂ
  cutoff : IsCutoff c
  period : ∀ i, 0 < p i
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, p i = 2 * H * ℓ
  first : ∀ i, p 0 ≤ p i
  third : ∀ i, 3 * p i ≤ p (i + k)
  sites : ∀ i, Tendsto (fun N => (n 0 i N : ℝ)) atTop atTop
  /-- The box `i + k` of the schedule `l` at the depth `N` and the box `i` of the schedule `l + 1` at the depth `N + K` are the same lattice. -/
  same : ∀ l i N, n l (i + k) N = n (l + 1) i (N + K)
  bare : ∀ l i N, ∀ δ ∈ Icc lo hi, (b l i N δ).im = 0
  F_eq : ∀ l i N, ∀ δ ∈ Icc lo hi, F l i N δ = (Real.exp (-u l i N δ) * partitionA (n l i N) c (b l i N δ).re : ℝ)
  FP_eq : ∀ l i N, ∀ δ ∈ Icc lo hi, FP l i N δ = (Real.exp (-u l i N δ) * partitionP (n l i N) c (b l i N δ).re : ℝ)

/-- The family of `Family.Good` made of these partition functions. -/
def Schedules.family (P : Schedules) : Family where
  R := P.R
  lo := P.lo
  hi := P.hi
  C₁ := P.C₁
  k := P.k
  K := P.K
  V i := (P.p i / P.p 0)^4
  F := P.F
  FP := P.FP
  b := P.b
  q l i N β := partitionP (P.n l i N) P.c β / partitionA (P.n l i N) P.c β

/-- The model of the schedule `0`, the one of the theory. -/
def Schedules.model (P : Schedules) : Model := P.family.slice 0

/-- **The estimates that remain.** As `RealEstimates`, for all schedules; `weak` for the schedule `0` only. -/
structure Schedules.Estimates (P : Schedules) : Prop where
  R : 0 < P.R
  lo : 0 ≤ P.lo
  hi : P.hi ≤ P.R / 8
  C₁ : 0 < P.C₁
  space : P.lo + 4 * P.C₁ ≤ P.hi
  /-- **ESTIMATE, not proved**, with one `M` for all schedules. -/
  size : ∃ M : ℝ, ∀ l i N, DifferentiableOn ℂ (P.F l i N) (Metric.ball 0 P.R) ∧ DifferentiableOn ℂ (P.FP l i N) (Metric.ball 0 P.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.F l i N z‖ ≤ Real.exp (M * P.family.V i) ∧ ‖P.FP l i N z‖ ≤ Real.exp (M * P.family.V i)
  /-- **ESTIMATE, not proved**, for each schedule separately. -/
  twist : ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε
  /-- **ESTIMATE, not proved**, with one `A` for all schedules. -/
  floor : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi, Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re
  /-- **ESTIMATE, not proved**, with one `c` and one `D` for all schedules. -/
  rate : ∃ c > 0, ∃ D : ℝ, ∀ l i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
    c * (y - x) ≤ (P.b l i N y).re - (P.b l i N x).re ∧ (P.b l i N y).re - (P.b l i N x).re ≤ D * (y - x)
  /-- **ESTIMATE, not proved.** The smaller box has the smaller coupling `δ'`. -/
  shift : ∀ l i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re
  /-- **ESTIMATE, not proved**, for each schedule separately. -/
  sign : ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c → ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε
  weak : ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b 0 i N δ).re) atTop atTop

/-- One schedule as a family that does not depend on `l`. -/
def Partitions.schedules (P : Partitions) : Schedules where
  c := P.c
  p := P.p
  n _ := P.n
  R := P.R
  lo := P.lo
  hi := P.hi
  C₁ := P.C₁
  k := P.k
  K := P.K
  b _ := P.b
  u _ := P.u
  F _ := P.F
  FP _ := P.FP
  cutoff := P.cutoff
  period := P.period
  periods := P.periods
  cells := P.cells
  first := P.first
  third := P.third
  sites := P.sites
  same _ := P.same
  bare _ := P.bare
  F_eq _ := P.F_eq
  FP_eq _ := P.FP_eq

end Energy

/-- **`RealInputs` with a sequence of schedules.** `even` and `arrays` speak about the schedule `0` only and are otherwise unchanged. -/
structure FamilyInputs (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop) where
  P : Energy.Schedules
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val
  estimates : P.Estimates
  /-- **NOT proved.** The construction of the fields for the schedule `0`. -/
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
    ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ), (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
        (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
        ∃ a : ArrayCore P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n 0 (q (s (v m))) (c (z (t n)))) (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e, Q a

/-- **Closed: the new list asks no more than the old one.** The old inputs are the case of a family that does not depend on `l`. -/
def FamilyAsksNoMore : Prop :=
  ∀ (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop) (I : RealInputs Q),
    ∃ J : FamilyInputs Q, J.P = I.P.schedules

/-- **The root with a sequence of schedules.** Conditional. The exact positivity `AuxiliaryPositive` of Step 5 is proved (#2573, #2581), so it is no premise. -/
def RootFromFamily : Prop := Nonempty (FamilyInputs fun a => a.Products) → Paper.SuperYangMills

end
end TargetReconstruction
