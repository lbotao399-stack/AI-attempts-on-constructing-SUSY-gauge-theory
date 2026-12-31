import DerivativeFields.WeakForm
import DerivativeFields.Lifts
import DerivativeFields.Linear

/-! # Probes and derivative operators -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}

/-! Probes contain a marked slot but no chosen replacement label. -/

/-- Arbitrary spectator labels. The integral ignores the entry of V at the marked slot. -/
structure Probe where
  k : ℕ
  j : Fin k
  V : Fin k → Label
  f : Fin k → Test
  sep : Sp f

def Probe.diff (p : Probe) (μ : Fin 4) : Probe :=
  ⟨p.k, p.j, p.V, testD μ p.j p.f, sep_testD p.sep μ p.j⟩

def Regular (G : Points) : Prop :=
  ∀ k V, ContDiffOn ℝ ∞ (fun x => G k x V) {x | Injective x}

def read (R' : Renormalization P.tr) (s : Selection P.R) (p : Probe)
    (V : Label) (i N : ℕ) : ℂ :=
  corrAO R' (s.p i) (s.c N) (List.ofFn fun a => (update p.V p.j V a, p.f a))

def row (h : Regular G) (p : Probe) : Module.Dual ℂ Label where
  toFun v := smear (fun x => G p.k x (update p.V p.j v)) p.f
  map_add' v w := by
    unfold smear
    rw [← integral_add (density_int (h _ _).continuousOn p.sep)
      (density_int (h _ _).continuousOn p.sep)]
    congr 1
    funext x
    simp only [density, MultilinearMap.map_update_add, add_mul]
  map_smul' c v := by
    simp only [smear, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext x
    simp only [density, MultilinearMap.map_update_smul, smul_eq_mul, mul_assoc]

def table (h : Regular G) : Label →ₗ[ℂ] (Probe → ℂ) := LinearMap.pi (row h)

def target (h : Regular G) (μ : Fin 4) : Label →ₗ[ℂ] (Probe → ℂ) :=
  LinearMap.pi (fun p => -row h (p.diff μ))

theorem row_tiny (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (p : Probe) (V : Label) :
    Tiny fun i N => read R' s p V i N - row h p V :=
  hw s p.k _ p.f p.sep

/-! Equivalence at a single component, for every field and every tuple. -/

/-- One direction of the repository derivative clause. -/
def Pointwise (G : Points) (μ : Fin 4) (D : Module.End ℂ Label) : Prop :=
  ∀ k (j : Fin k) (V : Fin k → Label) (x : Fin k → E4), Injective x →
    HasDerivAt (fun t : ℝ => G k (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ))) V)
      (G k x (update V j (D (V j)))) 0

theorem clause_iff : DerivativeClause G o ↔ ∀ μ, Pointwise G μ (o.der μ) :=
  ⟨fun h μ k j V x => h k j V x μ, fun h k j V x μ => h μ k j V x⟩

theorem pointwise_iff (h : Regular G) :
    Pointwise G μ D ↔ ∀ V, table h (D V) = target h μ V := by
  constructor
  · intro d V
    ext p
    have hm := (weak_iff (h p.k (update p.V p.j V))
      (h p.k (update p.V p.j (D V))).continuousOn p.j μ).mpr
    apply hm _ p.f p.sep
    intro x hx
    simpa only [update_self, update_idem] using d p.k p.j (update p.V p.j V) x hx
  intro d k j V
  apply (weak_iff (h k V) (h k (update V j (D (V j)))).continuousOn j μ).mp
  intro f hf
  have e := congrFun (d (V j)) (Probe.mk k j V f hf)
  change smear (fun x => G k x (update V j (D (V j)))) f =
    -smear (fun x => G k x (update V j (V j))) (testD μ j f) at e
  rwa [update_eq_self] at e

/-! A criterion for prescribed derivatives, independent of the limiting representative. -/

def want (R' : Renormalization P.tr) (s : Selection P.R) (μ : Fin 4)
    (V : Label) (p : Probe) (i N : ℕ) : ℂ :=
  -read R' s (p.diff μ) V i N

/-- Weak finite-lattice insertion. There is no continuum function in this predicate. -/
def Insertion (R' : Renormalization P.tr) (s : Selection P.R) (μ : Fin 4)
    (D : Module.End ℂ Label) : Prop :=
  ∀ V p, Tiny fun i N => read R' s p (D V) i N - want R' s μ V p i N

theorem want_tiny (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (μ : Fin 4)
    (V : Label) (p : Probe) :
    Tiny fun i N => want R' s μ V p i N - target h μ V p := by
  apply (row_tiny h hw (p.diff μ) V).neg.congr
  intro i N
  change -(_ - _) = -_ - -row h (p.diff μ) V
  ring

theorem tiny_match_iff {a b : ℂ} {F H : ℕ → ℕ → ℂ}
    (ha : Tiny fun i N => F i N - a) (hb : Tiny fun i N => H i N - b) :
    (Tiny fun i N => F i N - H i N) ↔ a = b := by
  constructor
  · intro h
    have z : Tiny fun _ _ => a - b :=
      ((ha.neg.add h).add hb).congr fun i N => by ring
    by_contra hn
    obtain ⟨i, hi⟩ := (z _ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).exists
    obtain ⟨N, hN⟩ := hi.exists
    exact lt_irrefl _ hN
  rintro rfl
  exact (ha.add hb.neg).congr fun i N => by ring

theorem insertion_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) :
    Insertion R' s μ D ↔ Pointwise (E.G s) μ D := by
  rw [pointwise_iff h]
  exact forall_congr' fun V => (forall_congr' fun p =>
    tiny_match_iff (row_tiny h hw p (D V)) (want_tiny h hw μ V p)).trans funext_iff.symm

/-! Bounded simultaneous tests and an explicit obstruction at a fixed degree. -/

/-- The columns of the fit live in the next engineering dimension. -/
def columns (R' : Renormalization P.tr) (s : Selection P.R) (n : ℕ) (p : Probe)
    (W : Label.dim (n+2)) : ℕ → ℕ → ℂ :=
  read R' s p W

def Calibration (R' : Renormalization P.tr) (s : Selection P.R) (μ : Fin 4) : Prop :=
  ∀ n, ∀ V ∈ Label.dim n, FiniteFit (columns R' s n) (want R' s μ V)

def restrictRow (h : Regular G) (n : ℕ) (p : Probe) : Module.Dual ℂ (Label.dim (n+2)) :=
  (row h p).comp (Label.dim (n+2)).subtype

theorem column_tiny (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (n : ℕ)
    (p : Probe) (W : Label.dim (n + 2)) :
    Tiny fun i N => columns R' s n p W i N - restrictRow h n p W :=
  row_tiny h hw p W

theorem fit_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E)
    (n : ℕ) (μ : Fin 4) (V : Label) :
    FiniteFit (columns R' s n) (want R' s μ V) ↔
      ∃ W ∈ Label.dim (n+2), table h W = target h μ V := by
  rw [finite_fit_iff (column_tiny h hw n) (want_tiny h hw μ V)]
  constructor
  · rintro ⟨W, he⟩
    exact ⟨W, W.property, funext he⟩
  rintro ⟨W, hm, he⟩
  exact ⟨⟨W, hm⟩, congrFun he⟩

theorem no_fit_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E)
    (n : ℕ) (μ : Fin 4) (V : Label) :
    (¬ FiniteFit (columns R' s n) (want R' s μ V)) ↔
      Witness (restrictRow h n) (target h μ V) := by
  rw [finite_fit_iff (column_tiny h hw n) (want_tiny h hw μ V), obstruction_iff]

/-! A single degree-controlled derivative on the full field space. -/

theorem calibrate (hd : Raises D) (hi : Insertion R' s μ D) :
    Calibration R' s μ := by
  intro n V hV
  apply fit_of_tiny (⟨D V, hd n V hV⟩ : Label.dim (n + 2))
  intro p
  exact (hi V p).neg.congr fun i N => neg_sub _ _

/-- The same choice works for any regular family realizing the separated correlations. -/
theorem operator_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) :
    Calibration R' s μ ↔ ∃ D, Raises D ∧ Insertion R' s μ D := by
  constructor
  · intro hc
    obtain ⟨D, hd, he⟩ := filtered_lift (L := table h) (B := target h μ)
      (fun n V hV => (fit_iff h hw n μ V).mp (hc n V hV))
    exact ⟨D, hd, (insertion_iff h hw).mpr ((pointwise_iff h).mpr he)⟩
  rintro ⟨D, hd, hi⟩
  exact calibrate hd hi

theorem derivative_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) :
    Calibration R' s μ ↔ ∃ D, Raises D ∧ Pointwise (E.G s) μ D := by
  rw [operator_iff h hw]
  exact exists_congr fun _ => and_congr_right' (insertion_iff h hw)

/-- No further freedom in measured directions. The operators can differ in the null space. -/
theorem modulo (h : Regular G) {D' : Module.End ℂ Label}
    (d : Pointwise G μ D) (d' : Pointwise G μ D') (V : Label) :
    D V - D' V ∈ LinearMap.ker (table h) := by
  rw [LinearMap.mem_ker, map_sub, (pointwise_iff h).mp d, (pointwise_iff h).mp d', sub_self]

/-! The exact kernel is the repository null submodule. -/

theorem table_ker (h : Regular G) : LinearMap.ker (table h) = FieldNodes.null G := by
  ext V
  rw [LinearMap.mem_ker]
  constructor
  · intro he k j W x hx
    apply Split.zero_of_sep (h k (update W j V)).continuousOn _ hx
    intro f hf
    exact congrFun he ⟨k, j, W, f, hf⟩
  intro hv
  funext p
  change (∫ x, density (fun x => G p.k x (update p.V p.j V)) p.f x) = 0
  rw [← integral_zero (μ := (volume : Measure (Fin p.k → E4))) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ box p.f
  · simp only [density, hv _ _ _ x (box_inj p.sep hx), zero_mul]
  simp only [density, prod_out hx, mul_zero]

theorem unique_modulo (h : Regular G) {D' : Module.End ℂ Label}
    (d : Pointwise G μ D) (d' : Pointwise G μ D') (V : Label) :
    D V - D' V ∈ FieldNodes.null G := by
  rw [← table_ker h]
  exact modulo h d d' V

theorem preserves_null (h : Regular G) (d : Pointwise G μ D) (hV : V ∈ FieldNodes.null G) :
    D V ∈ FieldNodes.null G := by
  rw [← table_ker h, LinearMap.mem_ker] at hV ⊢
  rw [(pointwise_iff h).mp d V]
  exact funext fun p => neg_eq_zero.mpr (congrFun hV (p.diff μ))

#print axioms DerivativeFields.Probe
#print axioms DerivativeFields.Probe.diff
#print axioms DerivativeFields.Regular
#print axioms DerivativeFields.read
#print axioms DerivativeFields.row
#print axioms DerivativeFields.table
#print axioms DerivativeFields.target
#print axioms DerivativeFields.row_tiny
#print axioms DerivativeFields.Pointwise
#print axioms DerivativeFields.clause_iff
#print axioms DerivativeFields.pointwise_iff
#print axioms DerivativeFields.want
#print axioms DerivativeFields.Insertion
#print axioms DerivativeFields.want_tiny
#print axioms DerivativeFields.tiny_match_iff
#print axioms DerivativeFields.insertion_iff
#print axioms DerivativeFields.columns
#print axioms DerivativeFields.Calibration
#print axioms DerivativeFields.restrictRow
#print axioms DerivativeFields.column_tiny
#print axioms DerivativeFields.fit_iff
#print axioms DerivativeFields.no_fit_iff
#print axioms DerivativeFields.calibrate
#print axioms DerivativeFields.operator_iff
#print axioms DerivativeFields.derivative_iff
#print axioms DerivativeFields.modulo
#print axioms DerivativeFields.table_ker
#print axioms DerivativeFields.unique_modulo
#print axioms DerivativeFields.preserves_null

end DerivativeFields
end
