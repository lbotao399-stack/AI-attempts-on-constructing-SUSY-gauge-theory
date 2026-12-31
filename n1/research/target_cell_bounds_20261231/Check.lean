import TargetCellBounds.SelectRows

/-! Check the chessboard estimate, homogeneous fills, mesh placement, canonical row control, and cutoff selection. -/

namespace CellBoundsClient
open TargetReconstruction TargetReconstruction.Cells TargetReconstruction.Cells.Board
open TargetReconstruction.UniformOrder Paper Filter Set
open scoped Topology SchwartzMap

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

example {H : ℕ} {X T : Type*} {Ty : T → X → Prop} {ρ : Fin 4 → X → X}
    {F : ((Fin 4 → ℤ) → X) → ℝ} {B : ℝ} (hH : 1 ≤ H)
    (hρ : ∀ μ t x, Ty t x → Ty t (ρ μ x))
    (h0 : ∀ a, Tiling H Ty a → 0 ≤ F a) (hB : ∀ a, Tiling H Ty a → F a ≤ B)
    (hs : ∀ a, Tiling H Ty a → ∀ q : Fin 4 → ℤ, F (fun n => a (n + q)) = F a)
    (hr : ∀ a, Tiling H Ty a → ∀ μ, F a ^ 2 ≤ F (up H ρ μ a) * F (dn H ρ μ a))
    (hp : ∀ a, Tiling H Ty a → (∃ t, ∀ n, Ty t (a n)) → F a ≤ 1)
    {a : (Fin 4 → ℤ) → X} (ha : Tiling H Ty a) : F a ≤ 1 :=
  tiling_le_one hH hρ h0 hB hs hr hp ha

example {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
    {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ} {F : (Index → X) → ℝ}
    (L : Reflects H Ty ρ F) {B : ℝ} (hb : ∀ a, Tiling H Ty a → F a ≤ B)
    {δ : ℝ} (hd : 0 < δ) (hw : ∀ x, δ ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty F w) (ha : Tiling H Ty a) : F a ≤ price H w a :=
  positive_weight L hb hd hw hr hp ha

example {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
    {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ} {F : (Index → X) → ℝ}
    (L : Reflects H Ty ρ F) {B : ℝ} (hb : ∀ a, Tiling H Ty a → F a ≤ B)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty F w) (ha : Tiling H Ty a) : F a ≤ price H w a :=
  weighted_chessboard L hb hw hr hp ha

example {H : ℕ} [NeZero H] {X T : Type} [Finite X] {Ty : T → X → Prop}
    {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ} {F : (Index → X) → ℝ}
    (L : Reflects H Ty ρ F) (hw : ∀ x, 0 ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty F w) (ha : Tiling H Ty a) : F a ≤ price H w a :=
  finite_chessboard L hw hr hp ha

example {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop} {w : X → ℝ}
    {N : (Index → X) → ℂ} {D s : ℂ} {C E : ℝ} {K : T → ℝ}
    (hs : s ≠ 0) (hd : D ≠ 0) (hc : 0 ≤ C) (hk : ∀ t, 0 ≤ K t)
    (hv : 1 ≤ E ^ ((2 * H) ^ 4) * ‖s * D‖)
    (hw : byKind Ty w (fun t => (E * C) * K t))
    (hm : ∀ a, Tiling H Ty a → ∀ t, (∀ n, Ty t (a n)) →
      ‖s * N a‖ ≤ (C * K t) ^ ((2 * H) ^ 4)) :
    PureEstimate H Ty (fun a => ‖N a / D‖) w :=
  filled_estimate hs hd hc hk hv hw hm

example {H : ℕ} [NeZero H] {X : Type} [Finite X] {a : Index → X}
    {ρ : Fin 4 → X → X} {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
    {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}
    (h : Fills p b C E tag N D s)
    (hp : PositivePairs H (hasTag tag) ρ (fun a => N a / D))
    (ha : Tiling H (hasTag tag) a) (ht : ∀ i, tag (a (rep i)) = i)
    (hc : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i) :
    ‖N a / D‖ ≤ (E * C) ^ (occupied p).card * ∏ i, b i :=
  filled_word h hp ha ht hc hr hb

example {H : ℕ} [NeZero H] {X : Type} [Finite X] {a : Index → X}
    {ρ : Fin 4 → X → X} {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
    {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}
    (h : Fills p b C E tag N D s)
    (hp : PositivePairs H (hasTag tag) ρ (fun a => N a / D))
    (ha : Tiling H (hasTag tag) a) (ht : ∀ i, tag (a (rep i)) = i)
    (hc : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i) :
    ‖N a / D‖ ≤ (E * C) ^ k * ∏ i, b i :=
  uniform_word h hp ha ht hc hr hb

example {k : ℕ} {b : Fin k → ℝ} {C E : ℝ} {z : ℂ} {A B : ℕ → ℂ}
    (hc : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i)
    (H : ∀ᶠ n in atTop, Nonempty (Realization b C E (A n)))
    (hz : Tendsto B atTop (𝓝 z)) (he : Tendsto (fun n => A n - B n) atTop (𝓝 0)) :
    ‖z‖ ≤ (E * C) ^ k * ∏ i, b i :=
  compare_fills hc hr hb H hz he

example {k : ℕ} {l : Fin k → Paper.Field} {r : Regulator}
    {s : Fin k → Orders} {B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : Factors k, InBox u (fun _ => cube (lengthOf r + B)) →
      ‖physicalWord r c l (fun i => u i)‖ ≤ C * ∏ i, gauge (s i) (u i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Fin k → Space) (u : Factors k),
      InBox u (fun i => boxAt (x i) B) →
      ‖physicalWord r c l (fun i => u i)‖ ≤ A * ∏ i, jets (s i) (u i) :=
  wrap_weighted hC h

example {k : ℕ} {l : Fin k → Paper.Field} {B C d : ℝ}
    (s : Fin k → Orders) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : Regulator, lengthOf r = d → CubeBound r c l s B C →
      ∀ (x : Fin k → Space) (u : Factors k), InBox u (fun i => boxAt (x i) B) →
        ‖physicalWord r c l (fun i => u i)‖ ≤ A * ∏ i, jets (s i) (u i) :=
  uniform_cube s hC

example (M : ℕ) {h x y : ℝ} (hh : 0 < h) (hx : x ≤ y) :
    ((bad M h x y).card : ℝ) * h ≤ y - x + h :=
  bad_bound M hh hx

example {k : ℕ} (M : ℕ) [NeZero M] {h : ℝ} {l u : Fin k → Space} (hh : 0 < h)
    (hi : ∀ i μ, l i μ ≤ u i μ) (hs : Fits M h l u) :
    ∃ (j : Fin 4 → ZMod M) (q : Fin k → Index),
      ∀ b : Factors k, InBox b (fun i => brick (l i) (u i)) → Placed M h j q b :=
  place_uniform M hh hi hs

example {k : ℕ} {D : Box k} (hD : ∀ i, IsCompact (D i)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d →
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ), (∀ n, 0 < a n) → (∀ n, NeZero (m n)) →
        Tendsto a atTop (𝓝 0) → Tendsto (fun n => (m n : ℝ) * a n) atTop (𝓝 d) →
          ∀ᶠ n in atTop, Placeable (m n) (a n) D :=
  placement_threshold hD

example {k : ℕ} {s : Fin k → Orders} {D : Box k} {A : ArrayForm (Sites k)}
    (hb : ∀ᶠ m in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ u : Factors k, InBox u D →
        ‖A m n (Boundary.tensor u)‖ ≤ C * ∏ i, jets (s i) (u i)) :
    ProductOrder A D :=
  order_from_jets hb

example {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)}
    (hD : UniformOrder.Separated D) (ho : ProductOrder A D) :
    ∃ s : Fin k → Orders, ∀ᶠ m in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ u : Factors k, InBox u D →
        ‖A m n (Boundary.tensor u)‖ ≤ C * ∏ i, jets (s i) (u i) :=
  order_to_jets hD ho

example {k M H : ℕ} [NeZero H] [NeZero M] {h : ℝ} {l u : Fin k → Space}
    {b : Factors k} {s : Fin k → Orders} {C E : ℝ} {z : ℂ}
    (A : GridFills M H h s C E b z) (hh : 0 < h)
    (hi : ∀ i μ, l i μ ≤ u i μ) (hs : Fits M h l u)
    (hb : InBox b (fun i => brick (l i) (u i))) (hc : 0 ≤ C) (hr : 1 ≤ E * C) :
    ‖z‖ ≤ (E * C) ^ k * ∏ i, jets (s i) (b i) :=
  A.bound hh hi hs hb hc hr

example {k : ℕ} {s : Fin k → Orders} {C E : ℝ} {b : Factors k} {z : ℂ}
    {A B : ℕ → ℂ} {a : ℕ → ℝ} {m H : ℕ → ℕ} {d : ℝ} {w : Fin k → ℝ}
    {l u : Fin k → Space} (hc : 0 ≤ C) (hr : 1 ≤ E * C)
    (hp : ∀ n, 0 < a n) (hm : ∀ n, NeZero (m n)) (hH : ∀ n, NeZero (H n))
    (ha : Tendsto a atTop (𝓝 0)) (hd : Tendsto (fun n => (m n : ℝ) * a n) atTop (𝓝 d))
    (hw : (∑ i, w i) < d) (hi : ∀ i μ, l i μ ≤ u i μ)
    (hu : ∀ i μ, u i μ - l i μ ≤ w i) (hb : InBox b (fun i => brick (l i) (u i)))
    (hf : ∀ᶠ n in atTop, GridFills (m n) (H n) (a n) s C E b (A n))
    (hz : Tendsto B atTop (𝓝 z)) (he : Tendsto (fun n => A n - B n) atTop (𝓝 0)) :
    ‖z‖ ≤ (E * C) ^ k * ∏ i, jets (s i) (b i) :=
  grid_limit hc hr hp hm hH ha hd hw hi hu hb hf hz he

example {k : ℕ} {D : Box k} (hD : ∀ i, IsCompact (D i)) :
    ∃ b : ℝ, 0 < b ∧ CanPlace b D :=
  can_place hD

example {k : ℕ} {l : Fin k → Paper.Field} {D : Box k}
    {R : ℕ → Regulator} {b : ℝ} {s : Fin k → Orders} {C E : ℝ}
    (h : CanonicalRow R c l D s C E b) (hp : CanPlace b D)
    (hc : 0 ≤ C) (hr : 1 ≤ E * C) (u : Factors k) (hu : InBox u D) {z : ℂ}
    (hz : Tendsto (fun n => physicalWord (R n) c l (fun i => u i)) atTop (𝓝 z)) :
    ‖z‖ ≤ (E * C) ^ k * ∏ i, jets (s i) (u i) :=
  h.control hp hc hr u hu hz

example {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}
    {m : ℕ} {L : ℝ} (hd : UniformOrder.Separated D) (h : BoundedAt A D s L m)
    (u v : UniformOrder.Inputs D) :
    capReading A m (vals v) - capReading A m (vals u) =
      ∑ t ∈ nonemptyFaces k, ((-1 : ℂ) ^ t.card) * capReading A m (face (vals u) (vals v) t) :=
  cap_expansion hd h u v

example {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}
    {m : ℕ} {L : ℝ} (hd : UniformOrder.Separated D) (h : BoundedAt A D s L m)
    (u v : UniformOrder.Inputs D) :
    dist (capReading A m (vals u)) (capReading A m (vals v)) ≤ changeBound L s u v :=
  cap_change hd h u v

example {k : ℕ} {l : Fin k → Paper.Field} {P : UniformOrder.Path c N a β Z} {D : Box k}
    (h : Compared P l D) (hD : UniformOrder.Separated D)
    (hc : CutoffLimits c N a β Z) :
    BoundedRows (latticeForm c N a β Z l) D :=
  h.bounded hD hc

example {P : UniformOrder.Path c N a β Z} (h : EvenComparison P)
    (hs : CenteredRows N c) (hc : CutoffLimits c N a β Z) :
    BoundedProducts c N a β Z :=
  h.bounded hs hc

example {k : ℕ} {l : Fin k → Paper.Field} {D : Box k}
    {R : ℕ → Regulator} {s : Fin k → Orders} {C E b : ℝ}
    (h : CanonicalRow R c l D s C E b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    CanonicalRow (R ∘ φ) c l D s C E b :=
  h.thin hφ

example {P : UniformOrder.Path c N a β Z} (h : EvenComparison P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    EvenComparison (P.thin (φ := fun _ => φ) (fun _ => hφ)) :=
  h.restrict hφ

example (P : UniformOrder.Path c N a β Z) (hs : CenteredRows N c)
    (B : MarkedOrders P) (h : EvenComparison P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      BoundedProducts c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
  selected_bounds P hs B h

end CellBoundsClient
