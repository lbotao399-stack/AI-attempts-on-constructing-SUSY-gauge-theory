import Mathlib

/-!
# From one block step to all depths: the connected coefficients of a product of labels

Closed statements about normed groups. No lattice occurs. They copy the recursion of
`overlap_schedule_products_dec26.md` (called *Products*) with the linear bounds of
`overlap_schedule_columns_dec26.md` (called *Columns*).

* `ExactStep`: a solution of the recursion satisfies the exact block step at each level.
* `RecursionExists`: the recursion has a solution for each start at the reference levels.
* `SourceRecursion`: the bound Products (6), first line, for `G`, `Q`, `z`, `v`, with a constant
  that is chosen before the depth `N` and before the maps.

**What is not here.** The scalars `W` of Products (6), and its second line (the difference of two
starts), are left out. That the maps of a lattice satisfy `Maps.Bounded` is the estimate of the
block step. It is not proved here, and nothing in this file finishes a step of the paper.

**Notation.** A level is a natural number `s`. Level `0` is the coarsest one and `N` is the start (`T`
in the notes). `M s = a₀/a_s` is the product of the ratios `L 1, …, L s`. For a set `I` of labels
`e I = ∑ (Δ i - 4)`, which is `w_I - 4` of Products (2).

**Where the text differs from the notes.**
1. A space at a level contains all roots at once, with the largest of the norms. The step `T` contains
   the sum over the children. The factors `L⁴` of this sum are counted in `kernel`.
2. The reading `S` is `(P D)⁻¹ P` of Products (4), one map. It has the same kernel as `P`.
3. The inverse `R` is `v ↦ L⁻⁴ 𝓜⁻¹ v`, copied to each child, as in the line for `v_{s+1}` of
   Products (4). The identity `𝓣 D = D 𝓜` of Columns (6) is used only in the form
   `T (D (R v)) = D v`, so no inverse of a map on all roots is asked for.
4. Where a set has no eligible reading (`w_I < w₀`), take the zero group for `V`. Then `S = 0`, and
   `kernel` is the bound for every `G`. This is Columns (3) with `max (w_I + 1) w₀`, because
   `w_I + 1 ≤ w₀` in this case.
5. The notes prescribe the start vector of a single label and take `0` for larger sets. Here each set
   may have a bounded start vector.
6. No scalars occur, since only additivity is used.

The text asks only `1 ≤ L` in general. From the reference level on, `ratio` gives `8 ≤ L ^ (17 / 20)`, hence `11 < L`.
This is why the sums over the levels converge.
-/

open Finset

namespace TargetReconstruction.Recursion

universe u

/-- The numbers of a schedule. They do not depend on the start `N`. -/
structure Schedule (ι : Type) where
  /-- The dimension of a label. -/
  Δ : ι → ℝ
  /-- The reference level `r_I` of a set of labels, Products (2). -/
  r : Finset ι → ℕ
  /-- `L s` is the ratio of the step between the levels `s - 1` and `s`. -/
  L : ℕ → ℝ
  /-- Bound for the lift, the reading, and a step on a vector with zero readings (`C_j`). -/
  k : ℕ → ℝ
  /-- The excess in the bound of the inverse: `L ^ (1 / (100 j))` in Columns (10). -/
  h : ℕ → ℝ
  /-- The scale polynomial of the product bound, Products (7). -/
  p : ℕ → ℝ
  /-- Bound for a step without a condition on the readings. It is used only below `r_I`. -/
  K : ℕ → ℝ
  /-- Bound for the start vectors at the reference levels. -/
  c₀ : ℝ

namespace Schedule

variable {ι : Type} (A : Schedule ι)

/-- `M s = a₀ / a_s`. -/
noncomputable def M (s : ℕ) : ℝ := ∏ i ∈ range s, A.L (i + 1)

/-- `w_I - 4`, Products (2). -/
noncomputable def e (I : Finset ι) : ℝ := ∑ i ∈ I, (A.Δ i - 4)

/-- The conditions on the numbers. -/
structure Admissible : Prop where
  /-- Products (2): "Every subset has reference at most that of the set." It is kept as in the note.
  The bound itself does not need it, because the subsets are bounded at every level. -/
  r_mono : ∀ I J : Finset ι, I.Nonempty → I ⊆ J → A.r I ≤ A.r J
  one_le_L : ∀ s, 1 ≤ A.L s
  one_le_k : ∀ s, 1 ≤ A.k s
  one_le_h : ∀ s, 1 ≤ A.h s
  one_le_p : ∀ s, 1 ≤ A.p s
  /-- Products §3, "Growth": a fixed power of a ratio is smaller than every power of `M`. -/
  L_growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ s, A.L (s + 1) ≤ C * A.M s ^ η
  /-- Products §3, "Growth", and the end of Columns §4: a constant at one level. -/
  k_growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ s, A.k s ≤ C * A.M s ^ η
  /-- Products §3, "Growth": the scale polynomial of (7). -/
  p_growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ s, A.p s ≤ C * A.M s ^ η
  /-- Columns §4, after (10): the excess of the inverse in a product over all levels. This is asked
  for `h` only. The constants `k` are never multiplied over the levels. -/
  h_growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ s, ∏ i ∈ range s, A.h i ≤ C * A.M s ^ η
  /-- Products §3: `C_j L ^ (-1 + 1/10 + 1/20) ≤ 1/4`. The factor `1 + k²` bounds `1 - D S`, the
  projection that extracts `Q`. The constants `k` are chosen before the ratio. -/
  ratio : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s →
    (1 + A.k s ^ 2) * A.k s * A.L (s + 1) ^ (-(17 / 20) : ℝ) ≤ 1 / 4

end Schedule

/-- The spaces and maps of a block step, for each level and each set of labels. -/
structure Maps (ι : Type) where
  /-- Coefficients of a set of labels at a level, for all roots. -/
  E : ℕ → Finset ι → Type u
  /-- Coordinates of the local fields that are read, for all roots. -/
  V : ℕ → Finset ι → Type u
  [groupE : ∀ s I, SeminormedAddCommGroup (E s I)]
  [groupV : ∀ s I, SeminormedAddCommGroup (V s I)]
  /-- The linear part of a step, with the sum over the children (`𝓣_s`). -/
  T : ∀ s I, E (s + 1) I →+ E s I
  /-- The lift of coordinates to a coefficient (`𝓓_s`), Columns §4. -/
  D : ∀ s I, V s I →+ E s I
  /-- The coordinates of a coefficient, `(𝓟 𝓓_s)⁻¹ 𝓟` of Products (4). -/
  S : ∀ s I, E s I →+ V s I
  /-- `L⁻⁴ 𝓜_s⁻¹`, copied to each child, Products (4) and Columns (6). -/
  R : ∀ s I, V s I →+ V (s + 1) I
  /-- The nonlinear part of a step at the set `I` (`[𝓝_s(·)]_I`), Products §2. -/
  P : ∀ s (I : Finset ι), (∀ J, E (s + 1) J) → E s I

attribute [instance] Maps.groupE Maps.groupV

namespace Maps

variable {ι : Type} [DecidableEq ι] (X : Maps.{u} ι) (A : Schedule ι) (N : ℕ)

/-- The estimates of one block step, at each level below the start `N`. For the maps of a lattice they
are the content of the notes, and they are not proved here. -/
structure Bounded : Prop where
  /-- Products (4): `S` is a left inverse of the lift. -/
  read_lift : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s ≤ N → ∀ v, X.S s I (X.D s I v) = v
  /-- Columns (6), with the inverse of the matrix applied. -/
  step_lift : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s < N → ∀ v,
    X.T s I (X.D (s + 1) I (X.R s I v)) = X.D s I v
  /-- Columns §4, first paragraph: the diagonal lift. -/
  lift_le : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s ≤ N → ∀ v,
    ‖X.D s I v‖ ≤ A.k s * ‖v‖
  /-- Columns §4, first paragraph: the reading and the inverse of `𝓟 𝓓`. -/
  read_le : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s ≤ N → ∀ G,
    ‖X.S s I G‖ ≤ A.k s * ‖G‖
  /-- Columns (3), summed over the `L⁴` children: zero readings through the weight `w_I` gain one
  power of `L` beyond `L ^ (4 - w_I)`. -/
  kernel : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s < N → ∀ G, X.S (s + 1) I G = 0 →
    ‖X.T s I G‖ ≤ A.k s * A.L (s + 1) ^ (-1 - A.e I) * ‖G‖
  /-- Columns (10), first line. -/
  inverse_le : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s < N → ∀ v,
    ‖X.R s I v‖ ≤ A.h s * A.L (s + 1) ^ A.e I * ‖v‖
  /-- Columns (2) with the lowest weight, as used in Products §3 for "the steps below its
  reference". -/
  general : ∀ I : Finset ι, I.Nonempty → ∀ s, s < A.r I → s < N → ∀ G,
    ‖X.T s I G‖ ≤ A.K s * ‖G‖
  /-- Products (7), summed over the partitions of `I` into at least two parts. For one label the sum
  is empty, so `P = 0` up to norm zero. -/
  product : ∀ I : Finset ι, I.Nonempty → ∀ s, s < N → ∀ G : ∀ J, X.E (s + 1) J,
    ‖X.P s I G‖ ≤ ∑ π : Finpartition I with 2 ≤ #π.parts,
      A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, ‖G J‖

/-- The nonlinear part at `I` depends only on the coefficients of the proper nonempty subsets,
Products §2: "construct the proper subsets first". -/
def Triangular : Prop := ∀ s (I : Finset ι) (G G' : ∀ J, X.E (s + 1) J),
  (∀ J, J.Nonempty → J ⊂ I → G J = G' J) → X.P s I G = X.P s I G'

/-- The recursion Products (3)-(5): first down (`z`, `Q`), then up (`v`). For one label `P = 0`, hence
`Q = z = 0` and `G = D v`, which is Products (3). -/
structure Solution (start : ∀ I : Finset ι, X.V (A.r I) I) where
  G : ∀ s I, X.E s I
  Q : ∀ s I, X.E s I
  z : ∀ s I, X.V s I
  v : ∀ s I, X.V s I
  Q_top : ∀ I : Finset ι, I.Nonempty → Q N I = 0
  z_eq : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s < N →
    z s I = X.S s I (X.T s I (Q (s + 1) I) + X.P s I (G (s + 1)))
  Q_eq : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s < N →
    Q s I = X.T s I (Q (s + 1) I) + X.P s I (G (s + 1)) - X.D s I (z s I)
  v_start : ∀ I : Finset ι, I.Nonempty → v (A.r I) I = start I
  v_succ : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s < N →
    v (s + 1) I = X.R s I (v s I - z s I)
  G_eq : ∀ I : Finset ι, I.Nonempty → ∀ s, A.r I ≤ s → s ≤ N → G s I = Q s I + X.D s I (v s I)
  /-- Products (5), below the reference level. -/
  G_low : ∀ I : Finset ι, I.Nonempty → ∀ s, s < A.r I → s < N →
    G s I = X.T s I (G (s + 1) I) + X.P s I (G (s + 1))

end Maps

/-- Products §2, "Exactness": the step (5) holds at each level, and at the start the coefficient is the
lift of a vector. So the `G` of a solution are the coefficients that the exact block steps produce from
this start. -/
def ExactStep : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (A : Schedule ι) (X : Maps.{u} ι) (N : ℕ),
    (∀ I : Finset ι, I.Nonempty → A.r I ≤ N) → X.Bounded A N →
    ∀ (start : ∀ I : Finset ι, X.V (A.r I) I) (Y : X.Solution A N start)
      (I : Finset ι), I.Nonempty →
      (∀ s, s < N → Y.G s I = X.T s I (Y.G (s + 1) I) + X.P s I (Y.G (s + 1))) ∧
      Y.G N I = X.D N I (Y.v N I)

/-- The recursion can be solved for each start, so `SourceRecursion` does not speak about nothing. -/
def RecursionExists : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Schedule ι) (X : Maps.{u} ι) (N : ℕ),
    (∀ I : Finset ι, I.Nonempty → A.r I ≤ N) → X.Triangular →
    ∀ start : ∀ I : Finset ι, X.V (A.r I) I, Nonempty (X.Solution A N start)

/-- **From one step to all depths**, Products (6), first line. The constant depends on `ε` and on the
numbers of the schedule. It is chosen before the start `N`, the maps and the start vectors. -/
def SourceRecursion : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Schedule ι), A.Admissible →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 → ∃ C : ℝ,
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ I : Finset ι, I.Nonempty → A.r I ≤ N) → X.Bounded A N →
      ∀ start : ∀ I : Finset ι, X.V (A.r I) I, (∀ I : Finset ι, I.Nonempty → ‖start I‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι), I.Nonempty → ∀ s, s ≤ N →
        ‖Y.G s I‖ ≤ C * A.M s ^ (A.e I + ε) ∧
        (A.r I ≤ s → ‖Y.Q s I‖ ≤ C * A.M s ^ (A.e I + ε) ∧
          ‖Y.v s I‖ ≤ C * A.M s ^ (A.e I + ε)) ∧
        (A.r I ≤ s → s < N → ‖Y.z s I‖ ≤ C * A.M s ^ (A.e I + ε))

end TargetReconstruction.Recursion
