import TargetActualBoard.TorusShift
import TargetActualBoard.TorusReflection
import TargetActualBoard.ActualBoardLaw
import TargetActualBoard.CenteredGridGeometry
import TargetActualBoard.AtlasBridge

/-! Check the exported theorems of `TargetActualBoard` across all 5 modules. -/

set_option autoImplicit false
noncomputable section

namespace ActualBoardClient
open TargetActualBoard TargetReconstruction TargetReconstruction.UniformOrder
  TargetReconstruction.Cells Paper Filter MeasureTheory Set
open scoped Topology BigOperators ComplexOrder SchwartzMap

/-! ## 1. `TargetActualBoard.TorusShift` -/

example {N : ℕ+} (d : Paper.Lattice N) (U : GaugeField N) (β : ℝ) (c : SU2 → ℝ) :
    wilsonWeight β c (translateGauge d U) = wilsonWeight β c U :=
  wilsonWeight_translate d U β c

example {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (q : Index) (O : Observable N) :
    latticeIntegral β c (shiftObs q O) = latticeIntegral β c O :=
  actual_latticeIntegral_shift β c q O

example {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (q : Index) (O : Observable N) :
    expectation β c (shiftObs q O) = expectation β c O :=
  actual_expectation_shift β c q O

/-! ## 2. `TargetActualBoard.TorusReflection` -/

example {N : ℕ+} {H m : ℕ} [NeZero H] [NeZero m]
    (hN : N.val = 2 * H * m) (μ : Fin 4) (x : Paper.Lattice N) :
    shiftedCellOf (H := H) (m := m) (reflectSite (opposite N) μ x) =
      TargetReconstruction.Cells.reflect μ (shiftedCellOf (H := H) (m := m) x) :=
  reflectSite_shiftedCellOf hN μ x

example {N : ℕ+} (μ : Fin 4) (O : Observable N) :
    reflectObs μ (reflectObs μ O) = O :=
  reflectObs_involutive μ O

example {N : ℕ+} (μ : Fin 4) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (O : Observable N) :
    expectation β c (reflectObs μ O) = expectation β c O :=
  actual_expectation_linear_reflection μ β hc O

/-! ## 3. `TargetActualBoard.ActualBoardLaw` -/

example (N : ℕ+) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    0 < latticeIntegral (N := N) β c (fun _ => 1) / massIntegral N ∧ massIntegral N ≠ 0 :=
  actual_vacuum_ratio_pos N β hc

example {N : ℕ+} {H m : ℕ} {X T : Type} {Ty : T → X → Prop} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m Ty ρ) (β : ℝ) (c : SU2 → ℝ)
    {a : Index → X} (ha : Board.Tiling H Ty a) (q : Index) :
    ‖expectation β c (B.obs (fun n => a (n + q)))‖ = ‖expectation β c (B.obs a)‖ :=
  B.expectation_shift_norm β c ha q

example {N : ℕ+} {H m : ℕ} {X T : Type} {Ty : T → X → Prop} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m Ty ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {a : Index → X} (μ : Fin 4)
    (hcov : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      B.obs (fun n => ρ μ (a (flipCell μ n))) = fun U => ζ • reflectObs μ (B.obs a) U) :
    ‖expectation β c (B.obs (fun n => ρ μ (a (flipCell μ n))))‖ = ‖expectation β c (B.obs a)‖ :=
  B.expectation_reflect_norm β hc μ hcov

example {N : ℕ+} {H m : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m Ty ρ) (β : ℝ) (c : SU2 → ℝ)
    (hrp : ActualTwoVectorRP B β c) {w : X → ℝ} {M δ : ℝ}
    (hb : ∀ a, Board.Tiling H Ty a → ‖expectation β c (B.obs a)‖ ≤ M)
    (hd : 0 < δ) (hw : ∀ x, δ ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty (fun a => ‖expectation β c (B.obs a)‖) w)
    {a : Index → X} (ha : Board.Tiling H Ty a) :
    ‖expectation β c (B.obs a)‖ ≤ price H w a :=
  B.positive_weight_bound β c hrp hb hd hw hr hp ha

example {N : ℕ+} {H m : ℕ} [NeZero H] {k : ℕ} {X : Type} [Finite X] {tag : X → Cell H}
    {ρ : Fin 4 → X → X} (B : ActualBoard N H m (hasTag tag) ρ)
    (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i)
    (hC : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i) :
    ‖expectation β c (B.obs a)‖ ≤ (E * C) ^ k * ∏ i, b i :=
  B.uniform_expectation_bound β hc hf hrp ha hlayout hC hr hb

example {N : ℕ+} {H m : ℕ} [NeZero H] {k : ℕ} {X : Type} [Finite X] {tag : X → Cell H}
    {ρ : Fin 4 → X → X} (B : ActualBoard N H m (hasTag tag) ρ)
    (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i) :
    Certified H p b C E (expectation β c (B.obs a)) :=
  B.certified β hc hf hrp ha hlayout

/-! ## 4. `TargetActualBoard.CenteredGridGeometry` -/

example {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ} {M : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z)
    {b : ℝ} {p : ℕ} (hdp : 2 * b ≤ d p) :
    Grid (P.cell p) b :=
  centeredGrid_unitCellGrid P hdp

example {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ}
    {H_row : ℕ → ℕ+} {K : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B (multiCellFactor H_row K))
      (fixedSpacing d (tiledSize B (multiCellFactor H_row K))) β Z)
    {b : ℝ} {p : ℕ} (hdp : 2 * (H_row p : ℝ) * b ≤ d p) :
    Grid (P.cell p) b :=
  centeredGrid_multiCellGrid P hdp

example {k : ℕ} {c : SU2 → ℝ} {B : ℕ+}
    {d : ℕ → ℝ} {M : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z)
    (hd : Tendsto d atTop atTop) {D : Box k} (hD : ∀ i, IsCompact (D i)) :
    ∃ b : ℝ, 0 < b ∧ CanPlace b D ∧
      ∀ᶠ p in atTop,
        ∃ g : Grid (P.cell p) b,
          (∀ n, g.h n = fixedSpacing d (tiledSize B M) p n) ∧
          (∀ n, (tiledSize B M p n : ℕ) = 2 * g.H n * g.m n) ∧
          (∀ᶠ n in atTop, Placeable (g.m n) (g.h n) D) :=
  centeredGrid_eventually_placeable P hd hD

/-! ## 5. `TargetActualBoard.AtlasBridge` -/

example {k M H : ℕ} [NeZero H] {h : ℝ}
    {s : Fin k → Orders} {C E : ℝ} {u : Factors k} {z : ℂ}
    {N : ℕ+} {m_cell : ℕ} {β : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c)
    (hplace : ∀ (j : Fin 4 → ZMod M) (q : Fin k → Index), Placed M h j q u →
      ∃ (X : Type) (_ : Finite X) (tag : X → Cell H) (ρ : Fin 4 → X → X)
        (B : ActualBoard N H m_cell (hasTag tag) ρ) (sc : ℂ) (a : Index → X),
        ActualHomogeneousBounds B β c (fun i => reduce H (q i)) (fun i => jets (s i) (u i)) C E sc ∧
        ActualTwoVectorRP B β c ∧
        Board.Tiling H (hasTag tag) a ∧
        (∀ i, tag (a (rep i)) = i) ∧
        expectation β c (B.obs a) = z) :
    GridFills M H h s C E u z :=
  gridFills_of_actualBoard hc hplace

example {k : ℕ} {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ}
    {M : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z)
    {l : Fin k → Paper.Field} {D : Box k} {s : Fin k → Orders} {C E b : ℝ} {p : ℕ}
    (hdp : 2 * b ≤ d p)
    (hcomp : ∀ u : Factors k, InBox u D →
      ∃ A : ℕ → ℂ,
        (∀ᶠ n in atTop,
          GridFills ((M p n : ℕ) * (B : ℕ)) 1 (fixedSpacing d (tiledSize B M) p n) s C E u (A n)) ∧
        Tendsto (fun n => A n - physicalWord (P.cell p n) c l (fun i => u i)) atTop (𝓝 0)) :
    CanonicalRow (P.cell p) c l D s C E b :=
  canonicalRow_on_centered_grid P hdp hcomp

example :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      ∃ (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z),
        CenteredRows (tiledSize B M) c ∧
        (MarkedOrders P → EvenComparison P →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            CutoffLimits c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) ∧
            BoundedProducts c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z)) :=
  centered_grid_selected_bounds

example :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      ∃ (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z),
        CenteredRows (tiledSize B M) c ∧
        (MarkedOrders P → EvenComparison P →
          ∃ φ g : ℕ → ℕ, StrictMono φ ∧ StrictMono g ∧
            CutoffLimits c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) ∧
            JointBudget c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) ∧
            CompactDistributions c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) g) :=
  centered_grid_select_distributions

example :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      ∃ (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z),
        CenteredRows (tiledSize B M) c ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
          {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
          {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V}
          {der : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ},
          (∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤) →
          CenteredPoints G j →
          MarkedOrders P →
          EvenComparison P →
          MarkedTable G j P →
          Euclidean o G →
          TargetLabels o o' j →
          LabelLaws G j der δ (fun α => o.adjointVariation (δ α)) z y w →
          UpperFluxLaws o G j δ z y →
          ShortDistance o G j →
          SuperYangMills :=
  centered_grid_table_root

end ActualBoardClient
