import TargetProductBridge.CorrectedSchedule
import TargetProductPeriods.EvenOrders
import TargetReconstruction.ProductInputs

/-!
# `#2474` `ProductBounds` from `MarkedOrders` Alone (`ProductsFromMarked`)

Directly addresses Point 2 of the `#2465` review:

In PR `#2474` (`Statements/ProductInputs.lean`), `ArrayCore.Products` replaces the uniform-in-period
clause `bounded` by `ProductBounds` (products of single-site test functions, common seminorm orders,
period-dependent constant).

Using `#2358`'s `TargetReconstruction.UniformOrder.marked_orders_iff` (given `Path` and
`CenteredRows`), we establish the exact equivalence:

```
ProductBounds c p N β Z ↔ MarkedOrders P
```

In particular, `ProductBounds` follows from **`MarkedOrders P` alone** — requiring:
- **NO `EvenComparison`**,
- **NO `ActualTwoVectorRP`**,
- **NO cutoff subsequence thinning `φ`**,
- **NO `k = 0`, `k = 1`, or odd-parity bounds** (all discharged automatically by `marked_orders_iff`).

We also extract `Path` and `CenteredRows` cleanly along any `#2474` `Energy.Partitions` selection
`(c, q, s, v, t, δ)` so `MarkedOrders` plugs straight into `ArrayCore.Products` and `CoreInputs`.
-/

set_option autoImplicit false
noncomputable section

namespace TargetProductBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder
open scoped BigOperators SchwartzMap

/-! ## 1. Exact equivalence between `#2474` `ProductBounds` and `#2358` `ProductEstimates` -/

/-- `#2358`'s `ProductEstimates` on `fixedSpacing p N` is definitionally `#2474`'s `ProductBounds`. -/
theorem productBounds_of_productEstimates
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (h : ProductEstimates c N (fixedSpacing p N) β Z) :
    ProductBounds c p N β Z := by
  intro k l D hK hO
  have hSep : Separated D := ⟨hK, fun y hy => hO fun i => hy i (Set.mem_univ i)⟩
  obtain ⟨s, hs⟩ := h k l D hSep
  exact ⟨s, hs.mono fun m ⟨B, hB, hm⟩ => ⟨B, hB, hm.mono fun n hn u hu => hn u hu⟩⟩

/-- Exact equivalence between `#2474`'s `ProductBounds` and `#2358`'s `ProductEstimates`. -/
theorem productBounds_iff_productEstimates
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} :
    ProductBounds c p N β Z ↔ ProductEstimates c N (fixedSpacing p N) β Z :=
  ⟨fun h => h.estimates, productBounds_of_productEstimates⟩

/-! ## 2. `#2474` `ProductBounds` from `MarkedOrders` alone (no `EvenComparison`, no RP!) -/

/-- Given `Path` and `CenteredRows`, **`MarkedOrders P` alone** implies `#2474`'s `ProductBounds`
— with no `EvenComparison`, no `ActualTwoVectorRP`, and no cutoff subsequence thinning. -/
theorem productBounds_of_markedOrders
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (hOrd : MarkedOrders P) :
    ProductBounds c p N β Z :=
  productBounds_of_productEstimates ((marked_orders_iff P hs).mp hOrd)

/-- Exact equivalence: given `Path` and `CenteredRows`, `#2474`'s `ProductBounds` is equivalent
to `MarkedOrders P` (even-parity words of length `k ≥ 2` only). -/
theorem productBounds_iff_markedOrders
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c) :
    ProductBounds c p N β Z ↔ MarkedOrders P :=
  productBounds_iff_productEstimates.trans (marked_orders_iff P hs).symm

/-- Direct `ArrayCore.Products` witness from `words` and `MarkedOrders` alone. -/
theorem arrayCore_products_of_markedOrders
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : ArrayCore c p N β e)
    (P : Path c N (fixedSpacing p N) β A.Z) (hs : CenteredRows N c)
    (hwords : ∀ (X : RawArray p N A.Z) ι, IsBare X A.mix ι → X.Bounded c β)
    (hOrd : MarkedOrders P) :
    A.Products :=
  ⟨hwords, productBounds_of_markedOrders P hs hOrd⟩

/-! ## 3. `CenteredRows` and `Path` extraction along `#2474` `Energy.Partitions` selections -/

/-- `CenteredRows` passes cleanly to arbitrary period (`ψ`) and cutoff (`φ`) subsequences. -/
theorem centeredRows_thin {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+}
    (hs : CenteredRows N c) {ψ φ : ℕ → ℕ} (hψ : StrictMono ψ) (hφ : StrictMono φ) :
    CenteredRows (fun m n => N (ψ m) (φ n)) c :=
  (hψ.tendsto_atTop.eventually hs).mono fun _ hm => hφ.tendsto_atTop.eventually hm

/-- Any `Energy.Partitions` with `P.Estimates`, thinned along strict-mono `(q, s, v)` for periods
and `(c, t)` for cutoffs at any `δ ∈ Icc P.lo P.hi`, automatically forms a `UniformOrder.Path`
for any parity-preserving renormalization matrix family `Z`. -/
theorem partitionsPath
    (P : Energy.Partitions) (E : P.Estimates)
    {c q s t v : ℕ → ℕ} (hc : StrictMono c) (hq : StrictMono q)
    (hs : StrictMono s) (ht : StrictMono t) (hv : StrictMono v)
    {δ : ℝ} (hδ : δ ∈ Icc P.lo P.hi)
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    Path P.c
      (fun m n => P.n (q (s (v m))) (c (t n)))
      (fixedSpacing (fun m => P.p (q (s (v m)))) (fun m n => P.n (q (s (v m))) (c (t n))))
      (fun m n => (P.b (q (s (v m))) (c (t n)) δ).re)
      Z :=
  let hqsv := (hq.comp (hs.comp hv)).tendsto_atTop
  let hct := (hc.comp ht).tendsto_atTop
  fixed_path P.cutoff
    (fun m => P.period (q (s (v m))))
    (P.periods.comp hqsv)
    (fun m => (P.sites (q (s (v m)))).comp hct)
    (fun m => (E.weak (q (s (v m))) δ hδ).comp hct)
    hZ

/-- Along any `#2474` `Energy.Partitions` selection `(c, q, s, v, t, δ)`, `CenteredRows P.n P.c`
plus **`MarkedOrders` alone** discharges `ProductBounds` (with no `EvenComparison` and no RP). -/
theorem partitions_productBounds_of_markedOrders
    (P : Energy.Partitions) (E : P.Estimates) (hCent : CenteredRows P.n P.c)
    {c q s t v : ℕ → ℕ} (hc : StrictMono c) (hq : StrictMono q)
    (hs : StrictMono s) (ht : StrictMono t) (hv : StrictMono v)
    {δ : ℝ} (hδ : δ ∈ Icc P.lo P.hi)
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0)
    (hOrd : MarkedOrders (partitionsPath P E hc hq hs ht hv hδ hZ)) :
    ProductBounds P.c
      (fun m => P.p (q (s (v m))))
      (fun m n => P.n (q (s (v m))) (c (t n)))
      (fun m n => (P.b (q (s (v m))) (c (t n)) δ).re)
      Z :=
  productBounds_of_markedOrders
    (partitionsPath P E hc hq hs ht hv hδ hZ)
    (centeredRows_thin hCent (hq.comp (hs.comp hv)) (hc.comp ht))
    hOrd

end TargetProductBridge
