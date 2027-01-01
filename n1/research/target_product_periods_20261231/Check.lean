import TargetProductPeriods.WeightLimit
import TargetProductPeriods.JointCompact

/-! Check the joint limit, the common cutoff sequence and both versions of the marked estimates. -/

namespace PeriodClient
open TargetReconstruction TargetReconstruction.UniformOrder Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
variable {P : Path c N a β Z} {w : ℕ → ℕ → ℂ} {Δ : ℕ → ℂ}
variable {D : Box k} {b : Factors k} {φ : ℕ → ℕ}

example (hD : Separated D) (hb : InBox b D) (m n : ℕ) (ξ : Frequency k) :
    response c N a β Z l m n (Boundary.tensor b) ξ =
      latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l
        (Boundary.tensor (modulated hD hb ξ)) :=
  response_tensor hD hb m n ξ

example {A : ArrayForm (Sites k)} (hD : Separated D)
    (p : ∀ u, InBox u D → ∃ z, ReadsTo A u z) (ho : ProductOrder A D) :
    ∃ (C : ℝ) (s : Fin k → Orders) (r : Fin k → ℝ),
      0 ≤ C ∧ (∀ i, 0 < r i) ∧ ∀ᶠ m in atTop, ∀ u, InBox u D →
        (∀ i, gauge (s i) (u i) < r i) → ∃ z : ℂ,
          Tendsto (fun n => A m n (Boundary.tensor u)) atTop (𝓝 z) ∧ ‖z‖ ≤ C :=
  common_rows hD p ho

example : ProductEstimates c N a β Z ↔ PeriodBounds c N a β Z := product_order_iff

example (E : Euclidean o G) :
    LatticeLimit G j c N a β Z ↔
      Path c N a β Z ∧ ProductEstimates c N a β Z ∧ ProductLimits G j c N a β Z :=
  period_iff E

example (E : Euclidean o G) (h : ProductEstimates c N a β Z)
    (p : ProductLimits G j c N a β Z) :
    WindowReads G j c N a β Z := product_windows E h p

example (h : ProductEstimates c N a β Z) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)),
      IsCompact K → K ⊆ ordered k → ∀ᶠ m in atTop, ∀ b : 𝓢(Fin k → Space,ℂ),
        tsupport b ⊆ K → ∃ z : ℂ,
          Tendsto (fun n => latticeCorrelation (N := N m (f n)) (a m (f n)) (β m (f n))
            c (Z m (f n)) l b) atTop (𝓝 z) :=
  h.compact

example (E : Euclidean o G) (P : Path c N a β Z) (B : ProductEstimates c N a β Z)
    (h : ProductClose G j c N a β Z) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ LatticeLimit G j c
      (fun m n => N m (f n)) (fun m n => a m (f n))
      (fun m n => β m (f n)) (fun m n => Z m (f n)) :=
  shared_limit E P B h

example (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
        Path c N a β Z ∧ ProductEstimates c N a β Z ∧ ProductClose G j c N a β Z) :=
  close_product_iff E

example (P : Path c N a β Z) (h : Separated D) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ u : Factors k, InBox u D → ∀ l : Fin k → Paper.Field,
      physicalWord (P.cell m n) c l (fun i => u i) =
        latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l (Boundary.tensor u) :=
  P.box_images h

example (P : Path c N a β Z) (hD : Separated D) :
    RawOrder P l D ↔ ProductOrder (latticeForm c N a β Z l) D :=
  raw_order_iff P hD

example (P : Path c N a β Z) (hb : Cuts b) (z : ℂ) :
    RawError P l b z ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ‖latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l (Boundary.tensor b) - z‖ < ε :=
  raw_error_iff P hb

example (P : Path c N a β Z) (hs : CenteredRows N c) :
    MarkedOrders P ↔ ProductEstimates c N a β Z := marked_orders_iff P hs

example (P : Path c N a β Z) (hs : CenteredRows N c) (E : Euclidean o G)
    (H : TargetLabels o o' j) :
    ProductClose G j c N a β Z ↔ CenteredPoints G j ∧ MarkedErrors G j P :=
  marked_error_iff P hs E H

example (L : LatticeLimit G j c N a β Z) (P : Path c N a β Z)
    (hs : CenteredRows N c) (E : Euclidean o G) :
    CenteredPoints G j ∧ MarkedOrders P ∧ MarkedErrors G j P :=
  marked_necessary L P hs E

example (h : VacuumLimit P w Δ) :
    (WeightedOrders P w ∧ WeightedErrors G j P w Δ) ↔ MarkedOrders P ∧ MarkedErrors G j P :=
  weighted_marked_iff h

example (P : Path c N a β Z) (hs : CenteredRows N c)
    (h : VacuumLimit P w Δ) (B : WeightedOrders P w) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      CutoffLimits c (depths f N) (depths f a) (depths f β) (depths f Z) ∧
      CompensatedLimits P w Δ f :=
  joint_compact P hs h B

example (P : Path c N a β Z) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (h : VacuumLimit P w Δ) (B : WeightedOrders P w) (p : WeightedErrors G j P w Δ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      LatticeLimit G j c (depths f N) (depths f a) (depths f β) (depths f Z) :=
  compensated_limit P hs E H h₀ h B p

example :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z ∧
        CenteredRows (tiledSize B M) c ∧
        ∀ m n, (tiledSize B M m n : ℝ) * fixedSpacing d (tiledSize B M) m n = d m :=
  centered_grid

example {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w' : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (hs : CenteredRows N c)
    (h₀ : CenteredPoints G j) (h : VacuumLimit P w Δ)
    (B : WeightedOrders P w) (p : WeightedErrors G j P w Δ)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w')
    (flux : UpperFluxLaws o G j δ z y) (s : ShortDistance o G j) :
    SuperYangMills :=
  compensated_root span P hs h₀ h B p E H laws flux s

end PeriodClient
