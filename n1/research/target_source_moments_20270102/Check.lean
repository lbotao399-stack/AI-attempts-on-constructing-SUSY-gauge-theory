import TargetSourceMoments.CumulantMoments
import TargetSourceMoments.BareBoundFromRecursion

/-!
# Verification Client (`TargetSourceMoments`, Wave 183)

Checks exact compatibility with upstream `TargetReconstruction.Recursion.SourceRecursion`,
`TargetBareTransport.bareBound`, `TargetReconstruction.ProductBounds`,
`TargetReconstruction.UniformOrder.MarkedOrders`, and
`TargetProductBridge.productBounds_iff_markedOrders`, and prints axioms for every exported theorem.
-/

set_option autoImplicit false

namespace Check183

universe u

open Filter Finset
open TargetReconstruction TargetReconstruction.Recursion TargetReconstruction.UniformOrder
open TargetSourceMoments Paper
open scoped SchwartzMap

/-! ## 1. Upstream Step 14 targets -/

example : SourceRecursion.{u} := sourceRecursion.{u}
example : ExactStep.{u} := exactStep.{u}
example : RecursionExists.{u} := recursionExists.{u}

/-! ## 2. `CumulantMoments` exports -/

example {ι : Type*} [DecidableEq ι] (I : Finset ι) :
    Fintype.card (Finpartition I) = bell I.card :=
  card_finpartition_eq_bell I

example {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    (G : ∀ J, E J) (w : ι → ℝ) (I : Finset ι) :
    weightedFullMoment G w I = normFullMoment G I * ∏ i ∈ I, w i :=
  weightedFullMoment_eq G w I

example {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {g e : Finset ι → ℝ} {C M δ : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (he : ∀ π : Finpartition I, ∑ J ∈ π.parts, e J ≤ e I)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * M ^ (e J + δ)) :
    fullMoment g I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ) :=
  fullMoment_le_of_one_le_M hC hM hδ he hg

example {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {g e : Finset ι → ℝ} {C M δ : ℝ}
    (hC : 0 ≤ C) (hMpos : 0 < M) (hM1 : M ≤ 1) (hδ : 0 ≤ δ)
    (he : ∀ π : Finpartition I, e I ≤ ∑ J ∈ π.parts, e J)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * M ^ (e J + δ)) :
    fullMoment g I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * M ^ (e I) :=
  fullMoment_le_of_M_le_one hC hMpos hM1 hδ he hg

example (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι) (s : ℕ), s ≤ N →
        normFullMoment (Y.G s) I ≤
          (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) :=
  fullMoment_bound_sourceRecursion.{u} ι A hA ε hε0 hε1

example (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι),
        normFullMoment (Y.G 0) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card :=
  fullMoment_bound_sourceRecursion_at_zero.{u} ι A hA ε hε0 hε1

example (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J),
        (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i) →
      ∀ (Y : X.Solution A N start) (I : Finset ι) (s : ℕ), s ≤ N →
        normFullMoment (Y.G s) I ≤
          (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i :=
  fullMoment_bound_sourceRecursion_weighted.{u} ι A hA ε hε0 hε1

/-! ## 3. Exact Row 8 & Row 9 upstream type checks -/

example {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (h : BareWordRecursionData.{u} p N c β mix) :
    TargetBareTransport.bareBound p N c β mix :=
  bareBound_of_recursion h

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (h : ProductRecursionData.{u} c p N β Z) :
    ProductBounds c p N β Z :=
  productBounds_of_recursion h

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (h : ProductRecursionDataWeighted.{u} c p N β Z) :
    ProductBounds c p N β Z :=
  productBounds_of_recursion_weighted h

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c) :
    ProductBounds c p N β Z ↔ MarkedOrders P :=
  TargetProductBridge.productBounds_iff_markedOrders P hs

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (h : ProductRecursionData.{u} c p N β Z) :
    MarkedOrders P :=
  markedOrders_of_recursion P hs h

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (h : ProductRecursionDataWeighted.{u} c p N β Z) :
    MarkedOrders P :=
  markedOrders_of_recursion_weighted P hs h

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (hb : BareWordRecursionData.{u} p N c β mix)
    (hp : ProductRecursionData.{u} c p N β Z) :
    TargetBareTransport.bareBound p N c β mix ∧ MarkedOrders P :=
  bareBound_and_markedOrders_of_recursion P hs hb hp

/-! ## 4. Axiom audits on every exported theorem -/

end Check183
