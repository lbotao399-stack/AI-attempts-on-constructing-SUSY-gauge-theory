import TargetProductBridge.CorrectedSchedule
import TargetProductBridge.ProductsFromMarked
import TargetProductBridge.BareDerivative
import TargetProductBridge.ProductBridgeRoot

/-!
# Verification Client (`TargetProductBridge`, Wave 177)

Checks exact headline theorem and constructor signatures across `CorrectedSchedule`,
`ProductsFromMarked`, `BareDerivative`, and `ProductBridgeRoot` via `example` (26 checks).
`verify.py` dynamically appends axiom queries for every exported declaration in
`declarations.tsv`.
-/

set_option autoImplicit false
noncomputable section

namespace ProductBridgeClient
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder
open TargetReconstruction.OneSite TargetReconstruction.Bounds
open TargetProductBridge
open scoped BigOperators SchwartzMap ContDiff

/-! ## 1. `TargetProductBridge.CorrectedSchedule` (4× coupling fix & arbitrary schedule) -/

example : (4 : ℝ) * (12 / (4 * Real.pi) ^ 2) = 3 / Real.pi ^ 2 :=
  four_mul_invGsq_coeff

example (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) :
    correctedStep13Coupling d N m n =
      4 * ((12 / (4 * Real.pi) ^ 2) * Real.log (fixedSpacing d N m n)⁻¹) :=
  correctedStep13Coupling_eq_four_mul_invGsq d N m n

example {d : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    (hd : ∀ m, 0 < d m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (correctedStep13Coupling d N m) atTop atTop :=
  tendsto_correctedStep13Coupling hd hN m

example (c₂ : ℝ) {d : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    (hd : ∀ m, 0 < d m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (twoLoopStep13Coupling c₂ d N m) atTop atTop :=
  tendsto_twoLoopStep13Coupling c₂ hd hN m

example {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop)
    (M : ℕ → ℕ → ℕ+) (hM : ∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop)
    (β : ℕ → ℕ → ℝ) (hβ : ∀ m, Tendsto (β m) atTop atTop)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    ArbitrarySchedule :=
  arbitrary_centered_schedule hℓ hHpos hHtop M hM β hβ Z hZ

example (S : ArbitrarySchedule) {ψ φ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hφ : StrictMono φ) : ArbitrarySchedule :=
  S.thin hψ hφ

example : Nonempty ArbitrarySchedule :=
  correctedStep13_choice_example

/-! ## 2. `TargetProductBridge.ProductsFromMarked` (`ProductBounds` from `MarkedOrders` alone) -/

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (h : ProductEstimates c N (fixedSpacing p N) β Z) :
    ProductBounds c p N β Z :=
  productBounds_of_productEstimates h

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} :
    ProductBounds c p N β Z ↔ ProductEstimates c N (fixedSpacing p N) β Z :=
  productBounds_iff_productEstimates

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (hOrd : MarkedOrders P) :
    ProductBounds c p N β Z :=
  productBounds_of_markedOrders P hs hOrd

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c) :
    ProductBounds c p N β Z ↔ MarkedOrders P :=
  productBounds_iff_markedOrders P hs

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : ArrayCore c p N β e)
    (P : Path c N (fixedSpacing p N) β A.Z) (hs : CenteredRows N c)
    (hwords : ∀ (X : RawArray p N A.Z) ι, IsBare X A.mix ι → X.Bounded c β)
    (hOrd : MarkedOrders P) :
    A.Products :=
  arrayCore_products_of_markedOrders A P hs hwords hOrd

example (P : Energy.Partitions) (E : P.Estimates) (hCent : CenteredRows P.n P.c)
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
  partitions_productBounds_of_markedOrders P E hCent hc hq hs ht hv hδ hZ hOrd

/-! ## 3. `TargetProductBridge.BareDerivative` (bare-only centred-difference `laws.derivative`) -/

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ p q (centralDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| :=
  centralDiffQuot_seminorm_bound e f p q

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) :
    Tendsto (fun t : ℝ => centralDiffQuot e t f) (𝓝[≠] 0) (𝓝 (-partialDeriv e f)) :=
  tendsto_centralDiffQuot e f

example {N : ℕ+} {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
    (F : SiteFields o N) {d : ℝ} (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4) (v v' : V) (hd : 0 < d)
    (hv : ∀ U, F.φ v' 0 U =
      ((N / (2 * d) : ℝ) : ℂ) • (OneSite.shift N μ (F.φ v 0) U - shiftInv N μ (F.φ v 0) U))
    (u u' : Word V) (f : Test) :
    F.value d β c (u ++ (v', f) :: u') =
      F.value d β c
        (u ++ (v, centralDiffQuot (EuclideanSpace.single μ 1) (d / N) f) :: u') :=
  siteFields_central_difference F β c μ v v' hd hv u u' f

example {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (hd : 0 < p m) (μ : Fin 4) (v v' : Bare)
    (hdiff : ∀ U : GaugeField (N m n * 2),
      bareField (N := N m n) 0 U (mix m n v') =
        ((N m n / (2 * p m) : ℝ) : ℂ) •
          (OneSite.shift (N m n) μ (fun V => bareField (N := N m n) 0 V (mix m n v)) U -
           shiftInv (N m n) μ (fun V => bareField (N := N m n) 0 V (mix m n v)) U))
    (u u' : Word X.R) (f : Test) :
    X.value c β m n (u ++ (ι v', f) :: u') =
      X.value c β m n
        (u ++ (ι v, centralDiffQuot (EuclideanSpace.single μ 1) (p m / N m n) f) :: u') :=
  rawArray_bare_central_difference hb c β m n hd μ v v' hdiff u u' f

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hD : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (r : Fin k → X.R) (b : Bare) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    ∀ᶠ m in atTop,
      S m (word (Function.update r i (ι (hD.D μ b))) g) =
        -S m (word (Function.update r i (ι b))
          (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
  cutoff_limit_bare_centralDiff hb hD hc hp hN hperiods hφ hS i μ r b g hIn

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hD : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (r : Fin k → X.R) (u₀ : Paper.Field → ℂ) (v₀ : Bare)
    (hr_eq : r i = X.b u₀ + ι v₀) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    ∀ᶠ m in atTop,
      S m (word (Function.update r i (ι (hD.D μ (ref u₀ + v₀)))) g) =
        -S m (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
  cutoff_limit_all_via_nullReference hb hnull hD hc hp hN hperiods hφ hS i μ r u₀ v₀ hr_eq g hIn

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hD : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : X.R →ₗ[ℂ] V} (honto : Function.Surjective π)
    {d : Fin 4 → V →ₗ[ℂ] V}
    (hbare_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v)))
    (href_compat : ∀ μ (u : Paper.Field → ℂ), d μ (π (X.b u)) = d μ (π (ι (ref u))))
    {W' : Word V → ℂ}
    (hlim : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    W' (word (Function.update u i (d μ (u i))) g) =
      -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
  period_limit_derivative_of_bareCentralDiff hb hnull hD hc hp hN hperiods hφ hψ hS hW
    honto hbare_proj href_compat hlim i μ u g hIn

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hD : BareCentralDiff p N mix)
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m)
    (hperiods : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hlawsS : X.Laws S)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (d : Fin 4 → V →ₗ[ℂ] V)
    (π : X.R →ₗ[ℂ] V) (honto : Function.Surjective π)
    (hkernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (hrot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r))
    (hstar : ∀ r, π (X.θ • r) = o.star (π r))
    (hlabel : ∀ u, π (X.b u) = timed j u)
    (hfaithful : ∀ u, timed j u = 0 → X.b u = 0)
    (W' : Word V → ℂ)
    (hlimit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (M : Submodule ℂ V) (hmom : MomentumOn W' M) (happrox : Approximated W' M)
    (hbare_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v)))
    (href_compat : ∀ μ (u : Paper.Field → ℂ), d μ (π (X.b u)) = d μ (π (ι (ref u)))) :
    ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W' k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
        (pointsOf W' k x (Function.update u i (d μ v))) 0 :=
  limitData_derivative_of_bareCentralDiff hb hnull hD hcutoff hperiod hperiods hcells hsites
    hφ hψ hS hW hlawsS o j d π honto hkernel hrot hstar hlabel hfaithful
    W' hlimit M hmom happrox hbare_proj href_compat

/-! ## 4. `TargetProductBridge.ProductBridgeRoot` (routing into `#2474` `rootFromProducts` / `ArrayCore.root`) -/

example : AuxiliaryPositive → Nonempty ReducedCoreInputs → Paper.SuperYangMills :=
  superYangMills_of_reducedCoreInputs

example (pos : AuxiliaryPositive) (S : ArbitrarySchedule)
    {e : ℕ → ℝ} (hzero : Tendsto e atTop (𝓝 0))
    (A : ReducedArrayCore S.c S.p S.N S.β e S.cutoff S.period S.periods S.sites S.coupling) :
    Paper.SuperYangMills :=
  superYangMills_of_arbitrarySchedule_array pos S hzero A

example (pos : AuxiliaryPositive) (I : ReducedCoreInputs) :
    CoreInputs fun a => a.Products :=
  I.toCoreInputs pos

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {hcutoff : IsCutoff c} {hperiod : ∀ m, 0 < p m} {hperiods : Tendsto p atTop atTop}
    {hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop}
    {hcoupling : ∀ m, Tendsto (β m) atTop atTop}
    (pos : AuxiliaryPositive)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (heven : ∀ m, ∀ᶠ n in atTop, Even (N m n).val)
    (A : ReducedArrayCore c p N β e hcutoff hperiod hperiods hsites hcoupling) :
    ArrayCore c p N β e :=
  A.toArrayCore pos hcells heven

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {hcutoff : IsCutoff c} {hperiod : ∀ m, 0 < p m} {hperiods : Tendsto p atTop atTop}
    {hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop}
    {hcoupling : ∀ m, Tendsto (β m) atTop atTop}
    (pos : AuxiliaryPositive)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (heven : ∀ m, ∀ᶠ n in atTop, Even (N m n).val)
    (hCent : CenteredRows N c)
    (A : ReducedArrayCore c p N β e hcutoff hperiod hperiods hsites hcoupling) :
    (A.toArrayCore pos hcells heven).Products :=
  A.toProducts pos hcells heven hCent

end ProductBridgeClient
