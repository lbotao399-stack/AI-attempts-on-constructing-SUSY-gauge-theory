import TargetUniformOrder.FiniteRoot

/-! External type checks for the two limits and the original reconstruction root. -/

namespace UniformOrderAudit
open TargetReconstruction TargetReconstruction.UniformOrder Paper Filter MeasureTheory
open scoped Topology SchwartzMap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {A : ArrayForm X} {K : Set X}

example (hK : IsCompact K) :
    UniformBound A K ↔ PointBounds A K ∧ CommonOrder A K :=
  uniform_iff hK

example (hK : IsCompact K) (h : PointBounds A K)
    (H : ∃ s : Orders, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ f : 𝓢(X,ℂ), tsupport f ⊆ K → ‖A m n f‖ ≤ B * gauge s f) :
    ∃ (C : ℝ) (t : Orders), ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ f : 𝓢(X,ℂ), tsupport f ⊆ K → ‖A m n f‖ ≤ C * t.sup (schwartzSeminormFamily ℂ X ℂ) f :=
  uniform hK h H

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

example : LatticeLimit G j c N a β Z ↔
    Preparation G j c N a β Z ∧ PeriodBounds c N a β Z := lattice_iff

example (P : Preparation G j c N a β Z) (B : PeriodBounds c N a β Z) :
    LatticeLimit G j c N a β Z := assemble P B

example (P : Preparation G j c N a β Z) (W : Weighted c N a β Z) :
    LatticeLimit G j c N a β Z := weighted_limit P W

example (P : Preparation G j c N a β Z) (R : PolynomialReads c N a β Z) :
    LatticeLimit G j c N a β Z := weighted_limit P (weighted_of_polynomial R)

example (R : Scalar G j c N a β Z) : Converges G j c N a β Z := R.converges

example (P : UniformOrder.Path c N a β Z) (R : Scalar G j c N a β Z) :
    LatticeLimit G j c N a β Z := scalar_limit P R

example (P : UniformOrder.Path c N a β Z) (R : WindowReads G j c N a β Z)
    (E : Euclidean o G) : LatticeLimit G j c N a β Z := window_limit P R E

example {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Preparation G j c N a β Z) (B : PeriodBounds c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  period_root span P B E H laws flux h

example {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : UniformOrder.Path c N a β Z) (B : Scalar G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  scalar_root span P B E H laws flux h

example {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : UniformOrder.Path c N a β Z) (B : WindowReads G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  window_root span P B E H laws flux h

example (Q : Atlas) {k : ℕ} (l : Fin k → Paper.Field) (r : ℕ) :
    UniformBound (latticeForm c N a β Z l) (Q.K k r) ↔
      ProbeBounds (latticeForm c N a β Z l) (Q.test k r) :=
  lattice_bounds_iff Q l r

example (Q : Atlas) (L : LatticeLimit G j c N a β Z) :
    CountableReads Q G j c N a β Z := read_original L Q

example (Q : Atlas) (P : UniformOrder.Path c N a β Z) (R : CountableReads Q G j c N a β Z)
    (E : Euclidean o G) : ∃ φ : ℕ → ℕ → ℕ, (∀ m, StrictMono (φ m)) ∧
      LatticeLimit G j c (thin φ N) (thin φ a) (thin φ β) (thin φ Z) :=
  selected P R E

example (Q : Atlas) (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), UniformOrder.Path c N a β Z ∧
      CountableReads Q G j c N a β Z) :=
  countable_iff Q E

example (Q : Atlas) (k : ℕ) : (repertoire Q k).Countable := repertoire_countable Q k

example {Q : Atlas} {B : UniformOrder.Window → Budget} {R : ℕ → Regulator}
    (E : Euclidean o G) (h : ∀ n, Stage Q G j c B n (R n)) {k : ℕ}
    (l : Fin k → Paper.Field) (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f) :
    Tendsto (fun n => latticeCorrelation (N := (R n).size) (R n).mesh (R n).beta
      c (R n).Z l f) atTop (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) *
        G k y fun i => j (TargetReconstruction.unit (l i)))) :=
  all_tests E h l f hf

example (Q : Atlas) (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    IsCutoff c ∧ Feasible Q G j c :=
  finite_iff Q E

example {Q : Atlas} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : UniformOrder.Path c N a β Z) (B : CountableReads Q G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  countable_root span P B E H laws flux h

example {Q : Atlas} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (hc : IsCutoff c) (hF : Feasible Q G j c)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  finite_root span hc hF E H laws flux h

end UniformOrderAudit
