import TargetProductBridge.ProductsFromMarked
import TargetProductBridge.BareDerivative

/-!
# Master Bridge into PR `#2474` (`ProductBridgeRoot`)

Combines all three review fixes and routes **straight into PR `#2474`'s**
`TargetReconstruction.rootFromProducts : AuxiliaryPositive → Nonempty (CoreInputs fun a => a.Products) → Paper.SuperYangMills`
and `TargetReconstruction.ArrayCore.root`:

1. **Point 1 (Arbitrary Step 13 schedule & 4× coupling fix)**:
   - `ReducedCoreInputs` accepts an **arbitrary** `P : Energy.Partitions` (with arbitrary fitted
     `P.b`, including 2-loop `log log` and complex-continued schedules).
   - `superYangMills_of_arbitrarySchedule_array` accepts an **arbitrary** `S : ArbitrarySchedule`
     (with arbitrary diverging `β`), keeping the corrected `β = (3 / π²) log(1/a)` schedule
     strictly as a choice-existence example (`correctedStep13_choice_example`).
2. **Point 2 (`ProductBounds` from `MarkedOrders` alone)**:
   - Replaces `#2474`'s `ProductBounds` directly by `#2358`'s `MarkedOrders` (even-parity words of
     length `k ≥ 2` only), with **NO `EvenComparison`**, **NO `ActualTwoVectorRP`**, and **NO
     cutoff thinning**.
3. **Point 3 (Bare-only centred-difference `laws.derivative`)**:
   - Removes `LowerLaws.derivative` from `ReducedLowerLaws` / `BareReducedLimitData` and discharges
     it from `BareCentralDiff p N mix` on **bare labels `Bare` ONLY**, passing to target labels
     `X.b u` through `#2419`'s `NullReference X ι c β ref` (already present in `ArrayCore`).
-/

set_option autoImplicit false
noncomputable section

namespace TargetProductBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder
open scoped BigOperators SchwartzMap

/-! ## 1. `ReducedLowerLaws` and `BareReducedLimitData` (no `laws.derivative`, bare diffs only) -/

/-- `LowerLaws` with the `derivative` clause removed (discharged by `BareDerivative`). -/
structure ReducedLowerLaws {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : Word V → ℂ) (M : Submodule ℂ V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) : Prop where
  conserved : ∀ α, NullOn W M (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))
  w_ne : w ≠ 0
  upper : ∀ α, NullOn W M (δ α (j (unit (.bilinear true))) - w • j (varied α))
  lower : ∀ α, NullOn W M (δ α (j (unit (.bilinear false))))

/-- `LimitData` with `laws.derivative` removed and replaced by:
- `bare_diff_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v))` (algebraic projection on
  bare labels ONLY), and
- `ref_diff_compat : ∀ μ u, d μ (π (X.b u)) = d μ (π (ι (ref u)))` (automatically satisfied
  whenever `π (X.b u) = π (ι (ref u))` in the continuum quotient `V = X.R / Null(W)`). -/
structure BareReducedLimitData {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) (ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare)
    (hD : BareCentralDiff p N mix) (W : Word X.R → ℂ) where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Paper.Field → ℂ)
  j : (Paper.Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  π : X.R →ₗ[ℂ] V
  onto : Function.Surjective π
  kernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0
  rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r)
  star : ∀ r, π (X.θ • r) = o.star (π r)
  label : ∀ u, π (X.b u) = timed j u
  faithful : ∀ u, timed j u = 0 → X.b u = 0
  bare_diff_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v))
  ref_diff_compat : ∀ μ (u : Paper.Field → ℂ), d μ (π (X.b u)) = d μ (π (ι (ref u)))
  W' : Word V → ℂ
  limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w
  M : Submodule ℂ V
  finite : FiniteDimensional ℂ M
  approximated : Approximated W' M
  momentum : MomentumOn W' M
  algebra : AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α))
  variation : LowerVariation o W' M j d δ z y R n
  laws : ReducedLowerLaws W' M j d δ z y w
  labels : TargetLabels o o' j
  flux : UpperFluxLaws o (pointsOf W') j δ z y
  interaction : ShortDistance o (pointsOf W') j
attribute [instance] BareReducedLimitData.group BareReducedLimitData.module

/-- Lift `BareReducedLimitData` to full `LimitData` by discharging `laws.derivative` from
`BareCentralDiff` (on bare labels only) + `NullReference`. -/
def BareReducedLimitData.toLimitData
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {hD : BareCentralDiff p N mix}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m)
    (hperiods : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hlawsS : X.Laws S)
    (Y : BareReducedLimitData X ι ref hD W) : LimitData X W where
  V := Y.V
  group := Y.group
  module := Y.module
  o := Y.o
  o' := Y.o'
  j := Y.j
  d := Y.d
  δ := Y.δ
  z := Y.z
  y := Y.y
  w := Y.w
  R := Y.R
  n := Y.n
  π := Y.π
  onto := Y.onto
  kernel := Y.kernel
  rot := Y.rot
  star := Y.star
  label := Y.label
  faithful := Y.faithful
  W' := Y.W'
  limit := Y.limit
  M := Y.M
  finite := Y.finite
  approximated := Y.approximated
  momentum := Y.momentum
  algebra := Y.algebra
  variation := Y.variation
  laws :=
    { derivative := limitData_derivative_of_bareCentralDiff hb hnull hD hcutoff hperiod hperiods
        hcells hsites hφ hψ hS hW hlawsS Y.o Y.j Y.d Y.π Y.onto Y.kernel Y.rot Y.star Y.label
        Y.faithful Y.W' Y.limit Y.M Y.momentum Y.approximated Y.bare_diff_proj Y.ref_diff_compat
      conserved := Y.laws.conserved
      w_ne := Y.laws.w_ne
      upper := Y.laws.upper
      lower := Y.laws.lower }
  labels := Y.labels
  flux := Y.flux
  interaction := Y.interaction

/-! ## 2. `ReducedArrayCore` (replaces `ProductBounds` by `MarkedOrders` + removes `laws.derivative`) -/

/-- Reduced version of `#2474`'s `ArrayCore` + `ArrayCore.Products`:
- `ProductBounds` is replaced by **`MarkedOrders` alone** (no `EvenComparison`, no `ActualTwoVectorRP`),
- `LimitData.laws.derivative` is discharged via **`BareCentralDiff` on bare labels only** +
  `NullReference`. -/
structure ReducedArrayCore (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m) (hperiods : Tendsto p atTop atTop)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hcoupling : ∀ m, Tendsto (β m) atTop atTop) where
  Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ
  mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare
  ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  antisymmetric : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k
  turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)
  equivariant : Equivariant ref
  bareDiff : BareCentralDiff p N mix
  words : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → X.Bounded c β
  markedOrders : MarkedOrders (fixed_path hcutoff hperiod hperiods hsites hcoupling blocks)
  null : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → NullReference X ι c β ref
  comparison : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ m, Nonempty (X.Comparison c β m)
  many : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
    ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R),
      0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
      (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
        ‖S m w‖ ≤ Real.exp (C * p m ^ 4) *
          (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod
  energy : ∀ (X : RawArray p N Z) ι, IsBare X mix ι →
    ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
      ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
        (ℓ ≤ 0 → Nonempty (BareReducedLimitData X ι ref bareDiff W))

/-- Convert `ReducedArrayCore` to `#2474`'s `ArrayCore` (discharging `LimitData.laws.derivative`
via `BareCentralDiff` + `NullReference` + `reflectionFromComparison`). -/
def ReducedArrayCore.toArrayCore
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {hcutoff : IsCutoff c} {hperiod : ∀ m, 0 < p m} {hperiods : Tendsto p atTop atTop}
    {hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop}
    {hcoupling : ∀ m, Tendsto (β m) atTop atTop}
    (pos : AuxiliaryPositive)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (heven : ∀ m, ∀ᶠ n in atTop, Even (N m n).val)
    (A : ReducedArrayCore c p N β e hcutoff hperiod hperiods hsites hcoupling) :
    ArrayCore c p N β e where
  Z := A.Z
  mix := A.mix
  ref := A.ref
  blocks := A.blocks
  antisymmetric := A.antisymmetric
  turns := A.turns
  equivariant := A.equivariant
  null := A.null
  comparison := A.comparison
  many := A.many
  energy := fun X ι hX φ ψ S W hφ hψ hS hW => by
    obtain ⟨ℓ, t, ht, hℓ, hY⟩ := A.energy X ι hX φ ψ S W hφ hψ hS hW
    refine ⟨ℓ, t, ht, hℓ, fun hle => (hY hle).map fun Y => ?_⟩
    have hlawsS : X.Laws S :=
      ⟨rotationFromReference _ _ _ _ _ _ X ι hcutoff hperiod hX
          (referenceFromNull _ _ _ _ _ _ X ι A.ref hcutoff hperiod hX A.turns A.equivariant
            (A.null X ι hX)) φ S hφ hS,
       fun m => (A.comparison X ι hX m).elim fun C =>
          reflectionFromComparison pos _ _ _ _ _ X m hcutoff (hperiod m) (heven m) C φ S hφ hS,
       A.many X ι hX φ S hφ hS⟩
    exact Y.toLimitData hX (A.null X ι hX) hcutoff hperiod hperiods hcells hsites
      hφ hψ hS hW hlawsS

/-- Discharge `#2474`'s `ArrayCore.Products` directly from `ReducedArrayCore.markedOrders`
and `CenteredRows` alone (no `EvenComparison`, no `ActualTwoVectorRP`). -/
theorem ReducedArrayCore.toProducts
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {hcutoff : IsCutoff c} {hperiod : ∀ m, 0 < p m} {hperiods : Tendsto p atTop atTop}
    {hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop}
    {hcoupling : ∀ m, Tendsto (β m) atTop atTop}
    (pos : AuxiliaryPositive)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (heven : ∀ m, ∀ᶠ n in atTop, Even (N m n).val)
    (hCent : CenteredRows N c)
    (A : ReducedArrayCore c p N β e hcutoff hperiod hperiods hsites hcoupling) :
    (A.toArrayCore pos hcells heven).Products :=
  arrayCore_products_of_markedOrders
    (A.toArrayCore pos hcells heven)
    (fixed_path hcutoff hperiod hperiods hsites hcoupling A.blocks)
    hCent
    A.words
    A.markedOrders

/-! ## 3. Master Theorem 1: `ReducedCoreInputs` → `#2474` `TargetReconstruction.rootFromProducts` -/

/-- Reduced version of `#2474`'s `CoreInputs fun a => a.Products`:
- Accepts an **arbitrary** `P : Energy.Partitions` (no hardcoded 1-loop `β`),
- Adds `centered : CenteredRows P.n P.c` (unconditionally satisfied on `centered_grid`),
- Replaces `ProductBounds` by **`MarkedOrders` alone** (no `EvenComparison`, no `ActualTwoVectorRP`),
- Discharges `LimitData.laws.derivative` from **`BareCentralDiff` on bare labels only** +
  `NullReference`. -/
structure ReducedCoreInputs where
  P : Energy.Partitions
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n i n).val
  centered : CenteredRows P.n P.c
  estimates : P.Estimates
  arrays : ∀ c q : ℕ → ℕ, ∀ (hc : StrictMono c) (hq : StrictMono q),
    ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
    ∀ s : ℕ → ℕ, ∀ (hs : StrictMono s), ∀ (H r e : ℕ → ℝ) (B : ℝ),
      (∀ m, P.model.At δ (q (s m)) c (H m) (r m) (e m)) → (∀ m, H m ≤ B) →
        ∃ t v : ℕ → ℕ, ∃ (ht : StrictMono t) (hv : StrictMono v),
          ∀ (hδ : δ ∈ Icc P.lo P.hi),
          Nonempty (ReducedArrayCore P.c
            (fun m => P.p (q (s (v m))))
            (fun m n => P.n (q (s (v m))) (c (t n)))
            (fun m n => (P.b (q (s (v m))) (c (t n)) δ).re)
            (fun m => e (v m))
            P.cutoff
            (fun m => P.period (q (s (v m))))
            (P.periods.comp (hq.comp (hs.comp hv)).tendsto_atTop)
            (fun m => (P.sites (q (s (v m)))).comp (hc.comp ht).tendsto_atTop)
            (fun m => (estimates.weak (q (s (v m))) δ hδ).comp (hc.comp ht).tendsto_atTop))

/-- Convert `ReducedCoreInputs` directly into `#2474`'s `CoreInputs fun a => a.Products`. -/
def ReducedCoreInputs.toCoreInputs (pos : AuxiliaryPositive) (I : ReducedCoreInputs) :
    CoreInputs fun a => a.Products where
  P := I.P
  even := I.even
  estimates := I.estimates
  arrays := fun c q hc hq => by
    have hwin_ae : ∀ᵐ δ : ℝ ∂volume.restrict I.P.model.window, δ ∈ Icc I.P.lo I.P.hi := by
      have hsub : I.P.model.window ⊆ Icc I.P.lo I.P.hi := fun δ hδ => by
        change δ ∈ Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁) at hδ
        exact ⟨by linarith [hδ.1, I.estimates.C₁], by linarith [hδ.2, I.estimates.C₁]⟩
      have hmeas : MeasurableSet I.P.model.window := measurableSet_Icc
      exact (ae_restrict_mem hmeas).mono fun _ h => hsub h
    filter_upwards [I.arrays c q hc hq, hwin_ae] with δ hδ hδ_mem s hs H r e B hAt hB
    obtain ⟨t, v, ht, hv, hA⟩ := hδ s hs H r e B hAt hB
    obtain ⟨A⟩ := hA hδ_mem
    have hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H' : ℕ, I.P.p (q (s (v m))) = 2 * H' * ℓ :=
      I.P.cells.imp fun _ h => ⟨h.1, (hq.comp (hs.comp hv)).tendsto_atTop.eventually h.2⟩
    have heven : ∀ m, ∀ᶠ n in atTop, Even (I.P.n (q (s (v m))) (c (t n))).val :=
      fun m => (hc.comp ht).tendsto_atTop.eventually (I.even (q (s (v m))))
    have hCent : CenteredRows (fun m n => I.P.n (q (s (v m))) (c (t n))) I.P.c :=
      centeredRows_thin I.centered (hq.comp (hs.comp hv)) (hc.comp ht)
    exact ⟨t, v, ht, hv, A.toArrayCore pos hcells heven, A.toProducts pos hcells heven hCent⟩

/-- **Headline Master Theorem 1**:
Routes `ReducedCoreInputs` straight into PR `#2474`'s `TargetReconstruction.rootFromProducts`. -/
theorem superYangMills_of_reducedCoreInputs
    (pos : AuxiliaryPositive) (h : Nonempty ReducedCoreInputs) :
    Paper.SuperYangMills :=
  TargetReconstruction.rootFromProducts pos (h.map (ReducedCoreInputs.toCoreInputs pos))

/-! ## 4. Master Theorem 2: Parameterized single-array theorem on ANY `ArbitrarySchedule` -/

/-- **Headline Master Theorem 2 (arbitrary fitted Step 13 schedule)**:
For **any** `S : ArbitrarySchedule` (accepting any diverging `β`, including 1-loop
`correctedStep13Coupling`, 2-loop `log log`, or fitted complex-continued schedules),
any vanishing energy sequence `e → 0`, and any `ReducedArrayCore` (using `MarkedOrders` alone
and `BareCentralDiff` on bare labels only), routes straight through PR `#2474`'s
`TargetReconstruction.ArrayCore.root` to `Paper.SuperYangMills`. -/
theorem superYangMills_of_arbitrarySchedule_array
    (pos : AuxiliaryPositive) (S : ArbitrarySchedule)
    {e : ℕ → ℝ} (hzero : Tendsto e atTop (𝓝 0))
    (A : ReducedArrayCore S.c S.p S.N S.β e S.cutoff S.period S.periods S.sites S.coupling) :
    Paper.SuperYangMills :=
  (A.toArrayCore pos S.cells S.even).root pos
    (A.toProducts pos S.cells S.even S.centered)
    hzero S.cutoff S.period S.periods S.cells S.sites S.coupling S.even

end TargetProductBridge
