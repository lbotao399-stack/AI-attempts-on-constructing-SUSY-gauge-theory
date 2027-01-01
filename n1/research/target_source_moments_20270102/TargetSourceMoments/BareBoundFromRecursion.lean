import TargetSourceMoments.CumulantMoments
import TargetBareTransport.FiniteBound
import TargetReconstruction.Statements.ProductInputs
import TargetProductBridge.ProductsFromMarked

/-!
# Wiring Step 14 (`SourceRecursion`) into Rows 8–9 (`ProductBounds` / `MarkedOrders` and `bareBound`)

Connects the depth-uniform `Finpartition` moment bounds of `TargetSourceMoments.CumulantMoments`
(proved directly from `TargetReconstruction.Recursion.sourceRecursion`) to the exact upstream
statements:
* Row 9 (`bound` of `BareListInputs`): `TargetBareTransport.bareBound`
* Row 8 (`products` of `BareListInputs`): `TargetReconstruction.ProductBounds`
* Row 8 (marked-order form via `TargetProductBridge.ProductsFromMarked`):
  `TargetReconstruction.UniformOrder.MarkedOrders`

## Honesty / Non-circularity boundary
Nothing here proves unconditionally that the target lattice satisfies Rows 8 or 9.
The explicit hypothesis structures (`BareWordRecursionData`, `ProductRecursionData`,
`ProductRecursionDataWeighted`) require only:
1. An admissible schedule `A` (independent of cutoff `n`, and for Row 8 also independent of the test
   functions `u`),
2. The single-step block bounds `X.Bounded A N_n` (NOT any all-depth moment bound),
3. Reference-level start bounds `‖start J‖ ≤ A.c₀` (or `A.c₀ * ∏ i ∈ J, w i`),
4. The algebraic `Finpartition` cumulant expansion identity for finite-cutoff bare-word values or
   `latticeCorrelation`.

All depth-`N_n`-uniform bounds on the connected coefficients and their `Finpartition` moment sums
are derived here solely from `TargetReconstruction.Recursion.sourceRecursion` and
`TargetSourceMoments.CumulantMoments`.

What remains open for unconditionally closing Rows 8–9:
* Constructing the lattice block-step maps `X` and proving `X.Bounded A N_n` for the target theory,
* Proving that finite-cutoff `bareValue` and `latticeCorrelation` admit the stated `Finpartition`
  cumulant expansions with `n`-independent schedule and prefactor, and
* For `MarkedOrders`, supplying `Path` and `CenteredRows` (and for `RawArray.Bounded`, supplying
  `TargetBareTransport.marked`).
-/

set_option autoImplicit false

open Filter Finset
open TargetReconstruction TargetReconstruction.Recursion TargetReconstruction.UniformOrder
open Paper
open scoped SchwartzMap

namespace TargetSourceMoments

universe u

/-! ## 1. Row 9: `TargetBareTransport.bareBound` from `SourceRecursion` -/

/-- Explicit, non-circular hypothesis connecting finite-cutoff `bareValue` of separated bare words
to Step 14 recursion instances whose schedule `A`, level `lvl`, loss `ε`, and prefactor `B` are
independent of the cutoff index `n`. -/
structure BareWordRecursionData
    (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) : Prop where
  expand : ∀ m (w : Word Bare), Separate (p m) w →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (I : Finset ι)
      (A : Schedule ι), A.Admissible ∧
    ∃ (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
    ∃ (lvl : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ n in atTop,
        ∃ (N_n : ℕ) (X : Maps.{u} ι),
          (∀ J : Finset ι, J.Nonempty → A.r J ≤ N_n) ∧
          lvl ≤ N_n ∧
          X.Bounded A N_n ∧
          ∃ (start : ∀ J : Finset ι, X.V (A.r J) J),
            (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) ∧
            ∃ (Y : X.Solution A N_n start) (f : Finpartition I → ℂ),
              bareValue (p m) (β m n) c (N m n) (mix m n) w = ∑ π : Finpartition I, f π ∧
              ∀ π : Finpartition I, ‖f π‖ ≤ B * ∏ J ∈ π.parts, ‖Y.G lvl J‖

/-- Special case of `BareWordRecursionData` evaluated at the coarsest scale `lvl = 0`. -/
theorem BareWordRecursionData.ofZeroLevel
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (h : ∀ m (w : Word Bare), Separate (p m) w →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (I : Finset ι)
        (A : Schedule ι), A.Admissible ∧
      ∃ (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
      ∃ (B : ℝ), 0 ≤ B ∧
        ∀ᶠ n in atTop,
          ∃ (N_n : ℕ) (X : Maps.{u} ι),
            (∀ J : Finset ι, J.Nonempty → A.r J ≤ N_n) ∧
            X.Bounded A N_n ∧
            ∃ (start : ∀ J : Finset ι, X.V (A.r J) J),
              (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) ∧
              ∃ (Y : X.Solution A N_n start) (f : Finpartition I → ℂ),
                bareValue (p m) (β m n) c (N m n) (mix m n) w = ∑ π : Finpartition I, f π ∧
                ∀ π : Finpartition I, ‖f π‖ ≤ B * ∏ J ∈ π.parts, ‖Y.G 0 J‖) :
    BareWordRecursionData.{u} p N c β mix := by
  refine ⟨fun m w sep => ?_⟩
  obtain ⟨ι, hfin, hdec, I, A, hA, ε, hε0, hε1, B, hB, hev⟩ := h m w sep
  refine ⟨ι, hfin, hdec, I, A, hA, ε, hε0, hε1, 0, B, hB, hev.mono ?_⟩
  rintro n ⟨N_n, X, href, hX, start, hsmall, Y, f, heq, hbound⟩
  exact ⟨N_n, X, href, Nat.zero_le N_n, hX, start, hsmall, Y, f, heq, hbound⟩

/-- Construct `BareWordRecursionData` from unnormalized starts bounded by `A.c₀ * ∏ i ∈ J, wt i`
(`0 < wt i`, independent of `n`) via `scaleMaps` and `scaleSolution`. -/
theorem BareWordRecursionData.ofWeighted
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (h : ∀ m (w : Word Bare), Separate (p m) w →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (I : Finset ι)
        (A : Schedule ι), A.Admissible ∧
      ∃ (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
      ∃ (lvl : ℕ) (B : ℝ) (wt : ι → ℝ), 0 ≤ B ∧ (∀ i, 0 < wt i) ∧
        ∀ᶠ n in atTop,
          ∃ (N_n : ℕ) (X : Maps.{u} ι),
            (∀ J : Finset ι, J.Nonempty → A.r J ≤ N_n) ∧
            lvl ≤ N_n ∧
            X.Bounded A N_n ∧
            ∃ (start : ∀ J : Finset ι, X.V (A.r J) J),
              (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, wt i) ∧
              ∃ (Y : X.Solution A N_n start) (f : Finpartition I → ℂ),
                bareValue (p m) (β m n) c (N m n) (mix m n) w = ∑ π : Finpartition I, f π ∧
                ∀ π : Finpartition I, ‖f π‖ ≤ B * ∏ J ∈ π.parts, ‖Y.G lvl J‖) :
    BareWordRecursionData.{u} p N c β mix := by
  refine ⟨fun m w sep => ?_⟩
  obtain ⟨ι, hfin, hdec, I, A, hA, ε, hε0, hε1, lvl, B, wt, hB, hwt, hev⟩ := h m w sep
  letI := hfin
  letI := hdec
  have hprod_pos : 0 < ∏ i ∈ I, wt i := Finset.prod_pos fun i _ => hwt i
  refine ⟨ι, hfin, hdec, I, A, hA, ε, hε0, hε1, lvl, B * ∏ i ∈ I, wt i,
    mul_nonneg hB hprod_pos.le, hev.mono ?_⟩
  rintro n ⟨N_n, X, href, hlvl, hX, start, hsmall, Y, f, heq, hbound⟩
  have hsmall' : ∀ J : Finset ι, J.Nonempty →
      @Norm.norm ((scaleMaps X wt hwt).V (A.r J) J) ((scaleMaps X wt hwt).groupV (A.r J) J).toNorm
        ⟨start J⟩ ≤ A.c₀ := by
    intro J hJ
    have hp : 0 < ∏ i ∈ J, wt i := Finset.prod_pos fun i _ => hwt i
    change (∏ i ∈ J, wt i)⁻¹ * ‖start J‖ ≤ A.c₀
    calc
      (∏ i ∈ J, wt i)⁻¹ * ‖start J‖ ≤ (∏ i ∈ J, wt i)⁻¹ * (A.c₀ * ∏ i ∈ J, wt i) :=
        mul_le_mul_of_nonneg_left (hsmall J hJ) (inv_nonneg.mpr hp.le)
      _ = A.c₀ := by field_simp [hp.ne']
  refine ⟨N_n, scaleMaps X wt hwt, href, hlvl, scaleMaps_bounded hX wt hwt,
    fun J => ⟨start J⟩, hsmall', scaleSolution Y wt hwt, f, heq, fun π => ?_⟩
  have hprod_eq :
      (∏ i ∈ I, wt i) * ∏ J ∈ π.parts, ((∏ i ∈ J, wt i)⁻¹ * ‖Y.G lvl J‖) =
        ∏ J ∈ π.parts, ‖Y.G lvl J‖ := by
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    have hinv : (∏ i ∈ I, wt i) * ∏ J ∈ π.parts, (∏ i ∈ J, wt i)⁻¹ = 1 := by
      rw [← finpartition_prod_prod_eq π wt, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun J _ => mul_inv_cancel₀ (Finset.prod_pos fun i _ => hwt i).ne'
    rw [hinv, one_mul]
  calc
    ‖f π‖ ≤ B * ∏ J ∈ π.parts, ‖Y.G lvl J‖ := hbound π
    _ = B * ((∏ i ∈ I, wt i) * ∏ J ∈ π.parts, ((∏ i ∈ J, wt i)⁻¹ * ‖Y.G lvl J‖)) := by
      rw [hprod_eq]
    _ = (B * ∏ i ∈ I, wt i) * ∏ J ∈ π.parts, ((∏ i ∈ J, wt i)⁻¹ * ‖Y.G lvl J‖) := by
      ring

/-- **Row 9 (`TargetBareTransport.bareBound`) from `SourceRecursion` and `Finpartition` expansions.** -/
theorem bareBound_of_recursion
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (h : BareWordRecursionData.{u} p N c β mix) :
    TargetBareTransport.bareBound p N c β mix := by
  intro m w sep
  obtain ⟨ι, hfin, hdec, I, A, hA, ε, hε0, hε1, lvl, B, hB, hev⟩ := h.expand m w sep
  letI := hfin
  letI := hdec
  obtain ⟨C, _, hmom⟩ := fullMoment_bound_sourceRecursion.{u} ι A hA ε hε0 hε1
  refine ⟨B * ((bell I.card : ℝ) * (max 1 C) ^ I.card * A.M lvl ^ (A.e I + ε)), ?_⟩
  refine hev.mono ?_
  rintro n ⟨N_n, X, href, hlvl, hX, start, hsmall, Y, f, heq, hbound⟩
  rw [heq]
  exact (norm_cumulantSum_le (Y.G lvl) B f hbound).trans
    (mul_le_mul_of_nonneg_left (hmom N_n X href hX start hsmall Y I lvl hlvl) hB)

/-- Composing `bareBound_of_recursion` with `TargetBareTransport.bounded_of_marked` yields
`RawArray.Bounded` once the one-slot test `TargetBareTransport.marked` is supplied. -/
theorem rawArray_bounded_of_recursion
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
    (hbare : IsBare X mix ι) (hc : IsCutoff c)
    (hrec : BareWordRecursionData.{u} p N c β mix)
    (hmarked : TargetBareTransport.marked p N c β Z mix ref) :
    X.Bounded c β :=
  TargetBareTransport.bounded_of_marked hbare hc (bareBound_of_recursion hrec) hmarked

/-! ## 2. Row 8: `TargetReconstruction.ProductBounds` and `MarkedOrders` from `SourceRecursion` -/

/-- Explicit, non-circular hypothesis connecting finite-cutoff `latticeCorrelation` on tensor
products of test functions to Step 14 recursion instances.
The seminorm orders `s` are independent of `(m, n, u)`.
The schedule `A`, loss `ε`, level `lvl`, and prefactor `B₀` may depend on period `m` (and on
`k, l, D`) but are strictly independent of cutoff `n` and test functions `u`. -/
structure ProductRecursionData
    (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ) : Prop where
  expand : ∀ k (l : Fin k → Field) (D : Fin k → Set Space),
    (∀ i, IsCompact (D i)) → {y | ∀ i, y i ∈ D i} ⊆ ordered k →
    ∃ s : Fin k → Finset (ℕ × ℕ),
      ∀ᶠ m in atTop,
        ∃ (A : Schedule (Fin k)), A.Admissible ∧
        ∃ (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
        ∃ (lvl : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ᶠ n in atTop,
            ∀ u : Fin k → 𝓢(Space, ℂ), (∀ i, tsupport (u i) ⊆ D i) →
              ∃ (N_nu : ℕ) (X : Maps.{u} (Fin k)),
                (∀ J : Finset (Fin k), J.Nonempty → A.r J ≤ N_nu) ∧
                lvl ≤ N_nu ∧
                X.Bounded A N_nu ∧
                ∃ (start : ∀ J : Finset (Fin k), X.V (A.r J) J),
                  (∀ J : Finset (Fin k), J.Nonempty → ‖start J‖ ≤ A.c₀) ∧
                  ∃ (Y : X.Solution A N_nu start) (f : Finpartition (Finset.univ : Finset (Fin k)) → ℂ),
                    latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l (Boundary.tensor u) =
                      ∑ π : Finpartition (Finset.univ : Finset (Fin k)), f π ∧
                    ∀ π : Finpartition (Finset.univ : Finset (Fin k)),
                      ‖f π‖ ≤ B₀ * ∏ J ∈ π.parts,
                        (‖Y.G lvl J‖ * ∏ i ∈ J, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i))

/-- Variant of `ProductRecursionData` accepting **unnormalized** multilinear starts bounded by
`A.c₀ * ∏ i ∈ J, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i)`. Requires `(0, 0) ∈ s i`
so that a vanishing seminorm forces `u i = 0` and hence `latticeCorrelation = 0`. -/
structure ProductRecursionDataWeighted
    (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ) : Prop where
  expand : ∀ k (l : Fin k → Field) (D : Fin k → Set Space),
    (∀ i, IsCompact (D i)) → {y | ∀ i, y i ∈ D i} ⊆ ordered k →
    ∃ s : Fin k → Finset (ℕ × ℕ), (∀ i, (0, 0) ∈ s i) ∧
      ∀ᶠ m in atTop,
        ∃ (A : Schedule (Fin k)), A.Admissible ∧
        ∃ (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
        ∃ (lvl : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ᶠ n in atTop,
            ∀ u : Fin k → 𝓢(Space, ℂ), (∀ i, tsupport (u i) ⊆ D i) →
              ∃ (N_nu : ℕ) (X : Maps.{u} (Fin k)),
                (∀ J : Finset (Fin k), J.Nonempty → A.r J ≤ N_nu) ∧
                lvl ≤ N_nu ∧
                X.Bounded A N_nu ∧
                ∃ (start : ∀ J : Finset (Fin k), X.V (A.r J) J),
                  (∀ J : Finset (Fin k), J.Nonempty →
                    ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i)) ∧
                  ∃ (Y : X.Solution A N_nu start) (f : Finpartition (Finset.univ : Finset (Fin k)) → ℂ),
                    latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l (Boundary.tensor u) =
                      ∑ π : Finpartition (Finset.univ : Finset (Fin k)), f π ∧
                    ∀ π : Finpartition (Finset.univ : Finset (Fin k)),
                      ‖f π‖ ≤ B₀ * ∏ J ∈ π.parts, ‖Y.G lvl J‖

/-- Special case of `ProductRecursionData` evaluated at the coarsest scale `lvl = 0`. -/
theorem ProductRecursionData.ofZeroLevel
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (h : ∀ k (l : Fin k → Field) (D : Fin k → Set Space),
      (∀ i, IsCompact (D i)) → {y | ∀ i, y i ∈ D i} ⊆ ordered k →
      ∃ s : Fin k → Finset (ℕ × ℕ),
        ∀ᶠ m in atTop,
          ∃ (A : Schedule (Fin k)), A.Admissible ∧
          ∃ (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
          ∃ (B₀ : ℝ), 0 ≤ B₀ ∧
            ∀ᶠ n in atTop,
              ∀ u : Fin k → 𝓢(Space, ℂ), (∀ i, tsupport (u i) ⊆ D i) →
                ∃ (N_nu : ℕ) (X : Maps.{u} (Fin k)),
                  (∀ J : Finset (Fin k), J.Nonempty → A.r J ≤ N_nu) ∧
                  X.Bounded A N_nu ∧
                  ∃ (start : ∀ J : Finset (Fin k), X.V (A.r J) J),
                    (∀ J : Finset (Fin k), J.Nonempty → ‖start J‖ ≤ A.c₀) ∧
                    ∃ (Y : X.Solution A N_nu start) (f : Finpartition (Finset.univ : Finset (Fin k)) → ℂ),
                      latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l (Boundary.tensor u) =
                        ∑ π : Finpartition (Finset.univ : Finset (Fin k)), f π ∧
                      ∀ π : Finpartition (Finset.univ : Finset (Fin k)),
                        ‖f π‖ ≤ B₀ * ∏ J ∈ π.parts,
                          (‖Y.G 0 J‖ * ∏ i ∈ J, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i))) :
    ProductRecursionData.{u} c p N β Z := by
  refine ⟨fun k l D hK hO => ?_⟩
  obtain ⟨s, hs⟩ := h k l D hK hO
  refine ⟨s, hs.mono ?_⟩
  rintro m ⟨A, hA, ε, hε0, hε1, B₀, hB₀, hm⟩
  refine ⟨A, hA, ε, hε0, hε1, 0, B₀, hB₀, hm.mono fun n hn u hu => ?_⟩
  obtain ⟨N_nu, X, href, hX, start, hsmall, Y, f, heq, hbound⟩ := hn u hu
  exact ⟨N_nu, X, href, Nat.zero_le N_nu, hX, start, hsmall, Y, f, heq, hbound⟩

/-- **Row 8 (`TargetReconstruction.ProductBounds`) from `SourceRecursion` and `Finpartition` expansions.** -/
theorem productBounds_of_recursion
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (h : ProductRecursionData.{u} c p N β Z) :
    ProductBounds c p N β Z := by
  intro k l D hK hO
  obtain ⟨s, hs⟩ := h.expand k l D hK hO
  refine ⟨s, hs.mono ?_⟩
  rintro m ⟨A, hA, ε, hε0, hε1, lvl, B₀, hB₀, hm⟩
  obtain ⟨C, _, hmom⟩ := fullMoment_bound_sourceRecursion.{u} (Fin k) A hA ε hε0 hε1
  let B : ℝ := B₀ * ((bell k : ℝ) * (max 1 C) ^ k * A.M lvl ^ (A.e Finset.univ + ε))
  have hB_nn : 0 ≤ B :=
    mul_nonneg hB₀ (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _))
      (Real.rpow_pos_of_pos (schedule_pos_M A hA lvl) _).le)
  refine ⟨B, hB_nn, hm.mono fun n hn u hu => ?_⟩
  obtain ⟨N_nu, X, href, hlvl, hX, start, hsmall, Y, f, heq, hbound⟩ := hn u hu
  let wt : Fin k → ℝ := fun i => (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i)
  have hwt_nn : 0 ≤ ∏ i : Fin k, wt i :=
    Finset.prod_nonneg fun i _ => apply_nonneg _ _
  have hm' := hmom N_nu X href hX start hsmall Y Finset.univ lvl hlvl
  rw [Finset.card_fin] at hm'
  rw [heq]
  calc
    ‖∑ π : Finpartition (Finset.univ : Finset (Fin k)), f π‖
        ≤ B₀ * normFullMoment (Y.G lvl) Finset.univ * ∏ i : Fin k, wt i :=
      norm_weighted_cumulantSum_le (Y.G lvl) wt B₀ f hbound
    _ ≤ B₀ * ((bell k : ℝ) * (max 1 C) ^ k * A.M lvl ^ (A.e Finset.univ + ε)) * ∏ i : Fin k, wt i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hB₀) hwt_nn
    _ = B * ∏ i : Fin k, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i) := rfl

/-- If `(0, 0) ∈ s i` and the `s i`-seminorm of `u i` vanishes, then `u i = 0`. -/
private lemma schwartz_eq_zero_of_sup_eq_zero {s : Finset (ℕ × ℕ)} (h0 : (0, 0) ∈ s)
    {u : 𝓢(Space, ℂ)} (hu : s.sup (schwartzSeminormFamily ℂ Space ℂ) u = 0) : u = 0 := by
  ext x
  have hle : schwartzSeminormFamily ℂ Space ℂ (0, 0) u ≤
      s.sup (schwartzSeminormFamily ℂ Space ℂ) u :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ Space ℂ) h0) u
  have h00 : SchwartzMap.seminorm ℂ 0 0 u ≤ 0 := by
    change schwartzSeminormFamily ℂ Space ℂ (0, 0) u ≤ 0
    exact hle.trans_eq hu
  have hnorm : ‖u x‖ ≤ SchwartzMap.seminorm ℂ 0 0 u := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℂ 0 0 u x
  exact norm_eq_zero.mp (le_antisymm (hnorm.trans h00) (norm_nonneg _))

/-- **Row 8 (`TargetReconstruction.ProductBounds`) from unnormalized weighted starts.** -/
theorem productBounds_of_recursion_weighted
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (h : ProductRecursionDataWeighted.{u} c p N β Z) :
    ProductBounds c p N β Z := by
  intro k l D hK hO
  obtain ⟨s, hs0, hs⟩ := h.expand k l D hK hO
  refine ⟨s, hs.mono ?_⟩
  rintro m ⟨A, hA, ε, hε0, hε1, lvl, B₀, hB₀, hm⟩
  obtain ⟨C, _, hmom⟩ := fullMoment_bound_sourceRecursion_weighted.{u} (Fin k) A hA ε hε0 hε1
  let B : ℝ := B₀ * ((bell k : ℝ) * (max 1 C) ^ k * A.M lvl ^ (A.e Finset.univ + ε))
  have hB_nn : 0 ≤ B :=
    mul_nonneg hB₀ (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _))
      (Real.rpow_pos_of_pos (schedule_pos_M A hA lvl) _).le)
  refine ⟨B, hB_nn, hm.mono fun n hn u hu => ?_⟩
  let wt : Fin k → ℝ := fun i => (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i)
  by_cases hpos : ∀ i : Fin k, 0 < wt i
  · obtain ⟨N_nu, X, href, hlvl, hX, start, hsmall, Y, f, heq, hbound⟩ := hn u hu
    have hm' := hmom N_nu X href hX wt hpos start hsmall Y Finset.univ lvl hlvl
    rw [Finset.card_fin] at hm'
    rw [heq]
    calc
      ‖∑ π : Finpartition (Finset.univ : Finset (Fin k)), f π‖
          ≤ B₀ * normFullMoment (Y.G lvl) Finset.univ :=
        norm_cumulantSum_le (Y.G lvl) B₀ f hbound
      _ ≤ B₀ * ((bell k : ℝ) * (max 1 C) ^ k * A.M lvl ^ (A.e Finset.univ + ε) * ∏ i : Fin k, wt i) :=
        mul_le_mul_of_nonneg_left hm' hB₀
      _ = B * ∏ i : Fin k, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i) := by
        dsimp only [B, wt]; ring
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hzero : wt i₀ = 0 := le_antisymm hi₀ (apply_nonneg _ _)
    have hu0 : u i₀ = 0 := schwartz_eq_zero_of_sup_eq_zero (hs0 i₀) hzero
    have ht0 : ∀ x, Boundary.tensor u x = 0 := fun x => by
      rw [Boundary.tensor_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hu0])
    have hcorr0 :
        latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l (Boundary.tensor u) = 0 := by
      simp [Paper.latticeCorrelation, ht0]
    rw [hcorr0, norm_zero]
    exact mul_nonneg hB_nn (Finset.prod_nonneg fun i _ => apply_nonneg _ _)

/-- **Row 8 (`TargetReconstruction.UniformOrder.MarkedOrders`) via `TargetProductBridge.productBounds_iff_markedOrders`.** -/
theorem markedOrders_of_recursion
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (h : ProductRecursionData.{u} c p N β Z) :
    MarkedOrders P :=
  (TargetProductBridge.productBounds_iff_markedOrders P hs).mp (productBounds_of_recursion h)

/-- Weighted variant giving `MarkedOrders P` from unnormalized starts. -/
theorem markedOrders_of_recursion_weighted
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (h : ProductRecursionDataWeighted.{u} c p N β Z) :
    MarkedOrders P :=
  (TargetProductBridge.productBounds_iff_markedOrders P hs).mp (productBounds_of_recursion_weighted h)

/-- Direct `ArrayCore.Products` witness from `words` and `ProductRecursionData`. -/
theorem arrayCore_products_of_recursion
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : ArrayCore c p N β e)
    (hwords : ∀ (X : RawArray p N A.Z) ι, IsBare X A.mix ι → X.Bounded c β)
    (h : ProductRecursionData.{u} c p N β A.Z) :
    A.Products :=
  ⟨hwords, productBounds_of_recursion h⟩

/-- Combined Rows 8–9 reduction from `SourceRecursion` data. -/
theorem bareBound_and_productBounds_of_recursion
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (hb : BareWordRecursionData.{u} p N c β mix)
    (hp : ProductRecursionData.{u} c p N β Z) :
    TargetBareTransport.bareBound p N c β mix ∧ ProductBounds c p N β Z :=
  ⟨bareBound_of_recursion hb, productBounds_of_recursion hp⟩

/-- Combined `bareBound` and `MarkedOrders` reduction from `SourceRecursion` data. -/
theorem bareBound_and_markedOrders_of_recursion
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (hb : BareWordRecursionData.{u} p N c β mix)
    (hp : ProductRecursionData.{u} c p N β Z) :
    TargetBareTransport.bareBound p N c β mix ∧ MarkedOrders P :=
  ⟨bareBound_of_recursion hb, markedOrders_of_recursion P hs hp⟩

end TargetSourceMoments
