import GeneratedCosts

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualNativeTorusWeight (Site torusShift torusShift_onto torusShift_add torusShift_zero)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947

/-!
## Degree-specific countable labels and the actual maximum of both row sums
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable {b c D : ℝ}

structure GraphPart (n k : ℕ) where
  Label : Type
  [enum : Countable Label]
  terms : FullIndex n → FullIndex n → Label → OrderedRow n k

attribute [instance] GraphPart.enum

def GraphPart.start (n k : ℕ) : GraphPart n k :=
  ⟨Empty,fun _ _ => Empty.elim⟩

def GraphPart.amount (r : GraphPart n k) (a : ℝ) (i j : FullIndex n) :=
  ∑' l, (r.terms i j l).size a i j

def GraphPart.mass (r : GraphPart n k) (a : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : FullIndex n =>
    max (∑ j, r.amount a i j) (∑ j, r.amount a j i))

theorem GraphPart.max_le (r : GraphPart n k) :
    r.mass a ≤ M ↔ ∀ i, (∑ j, r.amount a i j) ≤ M ∧ (∑ j, r.amount a j i) ≤ M := by
  simp [mass,Finset.sup'_le_iff,max_le_iff]

theorem GraphPart.le (r : GraphPart n k) (h : rowBudget r.terms a M) : r.mass a ≤ M :=
  r.max_le.mpr fun i => ⟨h.2.1 i,h.2.2 i⟩

theorem GraphPart.tight (r : GraphPart n k) (h : rowBudget r.terms a M) :
    rowBudget r.terms a (r.mass a) :=
  ⟨h.1,fun i => (r.max_le.mp le_rfl i).1,fun j => (r.max_le.mp le_rfl j).2⟩

theorem GraphPart.nonneg (r : GraphPart n k) (a : ℝ) : 0 ≤ r.mass a := by
  let i : FullIndex n := (0,0,0)
  apply le_trans _ (r.max_le.mp le_rfl i).1
  exact Finset.sum_nonneg fun _ _ => tsum_nonneg (fun _ => OrderedRow.nonneg _ _ _ _)

theorem GraphPart.init (n k : ℕ) [NeZero n] (a : ℝ) :
    (GraphPart.start n k).mass a = 0 :=
  le_antisymm ((GraphPart.start n k).le rowBudget.zero) (GraphPart.nonneg _ _)
end

/-!
## Common ends and curl map for the ordered linear and quadratic transfer
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

structure LinkPart (n k : ℕ) where
  Label : Type
  [enum : Countable Label]
  jets : FullIndex n → FullIndex n → Label → LinkJet n k

attribute [instance] LinkPart.enum

structure FineRows (n : ℕ) where
  first : GraphPart n 1
  second : GraphPart n 2

def FineRows.start (n : ℕ) : FineRows n := ⟨GraphPart.start n 1,GraphPart.start n 2⟩

structure HistoryBlock (m n : ℕ) where
  Q : Type
  [finite : Fintype Q]
  first : BlockRows m n 1 Q
  restore : FullIndex n → FullIndex n → FullIndex m → FullIndex m →
    OrderedRow m 2 → (Fin 2 → Q) → List (ColorEntry n)
  linear : LinkPart n 1
  quadratic : GraphPart m 1 → GraphPart n 1 → LinkPart n 2

attribute [instance] HistoryBlock.finite

omit [NeZero n] [NeZero m] in
def HistoryBlock.second (d : HistoryBlock m n) : BlockRows m n 2 d.Q where
  shift := d.first.shift
  Ep := d.first.Ep
  Eh := d.first.Eh
  Ψ := d.first.Ψ
  output := d.first.output
  localize := d.first.localize
  restore := d.restore

def BlockRows.advance (d : BlockRows m n k Q) (r : GraphPart m k) (u : LinkPart n k) :
    GraphPart n k where
  Label := (u.Label × (Fin k → historyLabel n)) ⊕
    ((FullIndex m × FullIndex m) × r.Label × (Fin k → Q))
  terms := joinRows (generated u.jets) (d.transfer r.terms)

def HistoryBlock.coarse (d : HistoryBlock m n) (r : GraphPart m 1) :=
  d.first.advance r d.linear

def HistoryBlock.act (d : HistoryBlock m n) (f : FineRows m) : FineRows n :=
  let u := d.coarse f.first
  ⟨u,d.second.advance f.second (d.quadratic f.first u)⟩

theorem HistoryBlock.shared (d : HistoryBlock m n) {l : 0 < L} {B C : ℝ}
    (e : BlockInputs l d.first c B C D) :
    BlockInputs l d.second c B C D where
  side := e.side
  particle := e.particle
  hole := e.hole
  curl := e.curl
  winding := e.winding
end

/-!
## Choose the width first and the two generation rates after the width
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

structure FreeRate where
  c : ℝ
  B : ℝ
  C : ℝ
  hc : 0 < c
  hB : 0 ≤ B
  hC : 0 ≤ C

structure Creation where
  c : ℝ
  M : ℝ
  hc : 0 < c
  hM : 0 ≤ M

def Creation.rate (g : Creation) (f : FreeRate) := min 1 (min f.c g.c)
def Creation.price (g : Creation) (k : ℕ) := genPrice g.c k g.M

theorem Creation.pos (g : Creation) (f : FreeRate) : 0 < g.rate f :=
  lt_min zero_lt_one (lt_min f.hc g.hc)

theorem Creation.nonneg (g : Creation) (k : ℕ) : 0 ≤ g.price k :=
  gen_nonneg g.hc g.hM k

structure HistoryScale where
  f : FreeRate
  L : ℕ
  hL : 3 < L
  D : ℝ
  hD : 0 ≤ D
  g : Creation
  h : Creation
  N : ℕ
  first : ∀ n ≥ N, readyBlock L n 1 (g.rate f) f.c f.B f.C D
  second : ∀ n ≥ N, readyBlock L n 2 (h.rate f) f.c f.B f.C D

theorem choose_scale (f : FreeRate) (b₀ : ℕ) :
    ∃ j ≥ b₀, ∀ D : ℝ, 0 ≤ D → ∀ g h : Creation,
      ∃ s : HistoryScale, s.f = f ∧ s.L = 3^j ∧ s.D = D ∧ s.g = g ∧ s.h = h := by
  obtain ⟨j,q,v,r⟩ := choose_width _ _ _ b₀ f.hc f.hB f.hC
  refine ⟨j,q,?_⟩
  intro D e g h
  obtain ⟨n,p⟩ := r D e 1 le_rfl (by decide) _ (g.pos f) (min_le_left _ _)
  obtain ⟨m,u⟩ := r D e 2 (by decide) le_rfl _ (h.pos f) (min_le_left _ _)
  exact ⟨⟨f,3^j,v,D,e,g,h,max n m,fun k a => p k ((le_max_left _ _).trans a),
    fun k a => u k ((le_max_right _ _).trans a)⟩,rfl,rfl,rfl,rfl,rfl⟩
end

/-!
## Primitive step bounds with the actual incoming and matched lower coefficient
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p : FineRows m}

def HistoryScale.positive (σ : HistoryScale) : 0 < σ.L :=
  lt_trans (by decide) σ.hL

def fullRows (r : GraphPart n k) (σ : HistoryScale) (g : Creation) :=
  rowBudget r.terms (g.rate σ.f) (2*g.price k)

def FineRows.valid (p : FineRows n) (σ : HistoryScale) :=
  fullRows p.first σ σ.g ∧ fullRows p.second σ σ.h

structure CompatibleStep (σ : HistoryScale) (d : HistoryBlock m n) (p : FineRows m) : Prop where
  side : σ.N ≤ n
  inherited : BlockInputs σ.positive d.first σ.f.c σ.f.B σ.f.C σ.D
  linear : linkBound d.linear.jets (21*σ.g.c) σ.g.M
  quadratic : fullRows p.first σ σ.g → fullRows (d.coarse p.first) σ σ.g →
    linkBound (d.quadratic p.first (d.coarse p.first)).jets (21*σ.h.c) σ.h.M

theorem BlockRows.advance_budget (d : BlockRows m n k Q) (g : Creation)
    (e : BlockInputs σ.positive d σ.f.c σ.f.B σ.f.C σ.D)
    (h : readyBlock σ.L n k (g.rate σ.f) σ.f.c σ.f.B σ.f.C σ.D)
    (w : k ≤ 2) (r : GraphPart m k) (u : LinkPart n k) (q : fullRows r σ g)
    (p : linkBound u.jets (21*g.c) g.M) :
    rowBudget (d.advance r u).terms (g.rate σ.f) (g.price k+(1/2:ℝ)*r.mass (g.rate σ.f)) := by
  have x := e.contract d σ.hL w σ.f.hc (g.pos σ.f)
    ((min_le_right _ _).trans (min_le_left _ _)) σ.f.hB σ.f.hC σ.hD h
    (r.nonneg _) (r.tight q)
  exact (p.generate g.hc (show g.rate σ.f ≤ g.c from
    (min_le_right _ _).trans (min_le_right _ _)) g.hM).join x

theorem GraphPart.propagate {r : GraphPart m k} {u : GraphPart n k} {g : Creation}
    (q : fullRows r σ g) (h : rowBudget u.terms (g.rate σ.f)
    (g.price k+(1/2:ℝ)*r.mass (g.rate σ.f))) : fullRows u σ g :=
  h.enlarge (by linarith [r.le q])
end

/-!
## Linear propagation before quadratic generation
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p : FineRows m}

def FineRows.mass₁ (p : FineRows n) (σ : HistoryScale) :=
  p.first.mass (σ.g.rate σ.f)

def FineRows.mass₂ (p : FineRows n) (σ : HistoryScale) :=
  p.second.mass (σ.h.rate σ.f)

theorem CompatibleStep.linear_step (e : CompatibleStep σ d p) (v : p.valid σ) :
    rowBudget (d.act p).first.terms (σ.g.rate σ.f)
      (σ.g.price 1+(1/2:ℝ)*p.mass₁ σ) :=
  d.first.advance_budget σ.g e.inherited (σ.first _ e.side) (by decide)
    p.first d.linear v.1 e.linear

theorem CompatibleStep.quadratic_step (e : CompatibleStep σ d p) (v : p.valid σ) :
    rowBudget (d.act p).second.terms (σ.h.rate σ.f)
      (σ.h.price 2+(1/2:ℝ)*p.mass₂ σ) :=
  d.second.advance_budget σ.h (d.shared e.inherited) (σ.second _ e.side) le_rfl
    p.second _ v.2 (e.quadratic v.1 (GraphPart.propagate v.1 (e.linear_step v)))

theorem CompatibleStep.propagate (e : CompatibleStep σ d p) (v : p.valid σ) :
    (d.act p).valid σ ∧
      (d.act p).mass₁ σ ≤ σ.g.price 1+(1/2:ℝ)*p.mass₁ σ ∧
      (d.act p).mass₂ σ ≤ σ.h.price 2+(1/2:ℝ)*p.mass₂ σ :=
  ⟨⟨GraphPart.propagate v.1 (e.linear_step v),GraphPart.propagate v.2 (e.quadratic_step v)⟩,
    (d.act p).first.le (e.linear_step v),(d.act p).second.le (e.quadratic_step v)⟩

theorem FineRows.start_valid (σ : HistoryScale) (n : ℕ) [NeZero n] :
    (FineRows.start n).valid σ := by
  refine ⟨rowBudget.zero.enlarge ?_,rowBudget.zero.enlarge ?_⟩
  · exact mul_nonneg (by norm_num) (σ.g.nonneg 1)
  exact mul_nonneg (by norm_num) (σ.h.nonneg 2)
end

/-!
## The ordered transfer starts at zero on the finest lattice
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p : FineRows m}

structure Blocking where
  depth : ℕ
  side : ℕ → ℕ
  pos : ∀ i, 0 < side i
  step : ∀ i, i < depth → HistoryBlock (side i) (side (i+1))

instance Blocking.side_nonzero (t : Blocking) (i : ℕ) : NeZero (t.side i) := ⟨(t.pos i).ne'⟩

def Blocking.atLevel (t : Blocking) : (i : ℕ) → FineRows (t.side i)
  | 0 => FineRows.start (t.side 0)
  | i+1 => if h : i < t.depth then (t.step i h).act (t.atLevel i)
    else FineRows.start (t.side (i+1))

def Blocking.accepts (t : Blocking) (σ : HistoryScale) :=
  ∀ i, ∀ h : i < t.depth, CompatibleStep σ (t.step i h) (t.atLevel i)

theorem Blocking.next (t : Blocking) {i : ℕ} (h : i < t.depth) :
    t.atLevel (i+1) = (t.step i h).act (t.atLevel i) := by
  rw [atLevel,dif_pos h]

theorem Blocking.valid (t : Blocking) (p : t.accepts σ) (i : ℕ) (q : i ≤ t.depth) :
    (t.atLevel i).valid σ := by
  induction i with
  | zero => exact FineRows.start_valid _ _
  | succ i e =>
    rw [t.next (show i < t.depth from q)]
    exact ((p i q).propagate (e (by omega))).1

theorem Blocking.sides (t : Blocking) (p : t.accepts σ) (i : ℕ) (q : i ≤ t.depth) :
    t.side 0 = σ.L^i * t.side i := by
  induction i with
  | zero => simp
  | succ i e =>
    rw [e (by omega),(p i q).inherited.side,pow_succ,mul_assoc]

theorem Blocking.sums (t : Blocking) (p : t.accepts σ) (i : ℕ) (q : i < t.depth) :
    (t.atLevel (i+1)).mass₁ σ ≤ σ.g.price 1+(1/2:ℝ)*(t.atLevel i).mass₁ σ ∧
    (t.atLevel (i+1)).mass₂ σ ≤ σ.h.price 2+(1/2:ℝ)*(t.atLevel i).mass₂ σ := by
  rw [t.next q]
  exact ((p i q).propagate (t.valid p i q.le)).2
end

/-!
## The terminal majorant is the sum of the two actual endpoint maxima
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p : FineRows m}

variable {t : Blocking}

def HistoryScale.provider (σ : HistoryScale) : OriginalHistory Blocking where
  valid t := t.accepts σ
  depth t := t.depth
  m1 t i := (t.atLevel i).mass₁ σ
  m2 t i := (t.atLevel i).mass₂ σ
  B1 := σ.g.price 1
  B2 := σ.h.price 2
  hB1 := σ.g.nonneg _
  hB2 := σ.h.nonneg _
  init1 t _ := GraphPart.init (t.side 0) 1 _
  init2 t _ := GraphPart.init (t.side 0) 2 _
  step1 t p i q := (t.sums p i q).1
  step2 t p i q _ _ := (t.sums p i q).2
  a := min (σ.g.rate σ.f) (σ.h.rate σ.f)
  ha := lt_min (σ.g.pos σ.f) (σ.h.pos σ.f)

def Blocking.lastRows (t : Blocking) := t.atLevel t.depth

def Blocking.labels (t : Blocking) := t.lastRows.first.Label ⊕ t.lastRows.second.Label

instance Blocking.countable (t : Blocking) : Countable t.labels := by
  unfold labels
  infer_instance

theorem Blocking.last_cost (t : Blocking) (σ : HistoryScale) :
    σ.provider.terminalCost t = t.lastRows.mass₁ σ + t.lastRows.mass₂ σ := rfl

theorem Blocking.first_budget (e : t.accepts σ) :
    rowBudget t.lastRows.first.terms σ.provider.a (t.lastRows.mass₁ σ) :=
  (t.lastRows.first.tight (t.valid e t.depth le_rfl).1).lower (min_le_left _ _)

theorem Blocking.second_budget (e : t.accepts σ) :
    rowBudget t.lastRows.second.terms σ.provider.a (t.lastRows.mass₂ σ) :=
  (t.lastRows.second.tight (t.valid e t.depth le_rfl).2).lower (min_le_right _ _)

def Blocking.expansion (t : Blocking) (e : t.accepts σ) :
    RootedExpansion (t.side t.depth) t.labels (σ.provider.terminalCost t) σ.provider.a :=
  pairedExpansion (t.first_budget e) (t.second_budget e)
end

/-!
## No free terminal graph or supplied stationary recurrence
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type} [Fintype Q]

variable {b c D : ℝ}

variable {σ : HistoryScale}

variable {t : Blocking}

def FineRows.raw (p : FineRows n) (A : Config n) :
    Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i j => (∑' l, (((p.first.terms i j l).linear i j).eval A).val) +
    ∑' l, (((p.second.terms i j l).quadratic i j).eval A).val

theorem Blocking.raw_eq (e : t.accepts σ) (A : Config (t.side t.depth)) :
    (t.expansion e).raw A = t.lastRows.raw A := by
  ext i j
  exact history_paired_read (t.first_budget e) (t.second_budget e) σ.provider.ha A i j

def Blocking.rowsAt (t : Blocking) (b : t.side t.depth = n) : FineRows n :=
  b ▸ t.lastRows

def Blocking.expandAt (t : Blocking) (b : t.side t.depth = n) (e : t.accepts σ) :
    RootedExpansion n t.labels (σ.provider.terminalCost t) σ.provider.a := by
  subst n
  exact t.expansion e

theorem Blocking.raw_at (b : t.side t.depth = n) (e : t.accepts σ) (A : Config n) :
    (t.expandAt b e).raw A = (t.rowsAt b).raw A := by
  subst n
  exact t.raw_eq e A

theorem Blocking.stationary {A : Config n} (e : t.accepts σ) (b : t.side t.depth = n)
    (h : 2*chartPrice s ≤ n) (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    Nonempty (Stationary (spinAverage ((t.rowsAt b).raw A)) (historyPrice s σ.provider)) := by
  rw [←t.raw_at b e]
  exact ⟨historyStationary s σ.provider e h ((t.expandAt b e).native q)⟩
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.GraphPart.max_le
#print axioms XuGap.MagneticGrid.GraphPart.le
#print axioms XuGap.MagneticGrid.GraphPart.tight
#print axioms XuGap.MagneticGrid.GraphPart.nonneg
#print axioms XuGap.MagneticGrid.GraphPart.init
#print axioms XuGap.MagneticGrid.HistoryBlock.shared
#print axioms XuGap.MagneticGrid.Creation.pos
#print axioms XuGap.MagneticGrid.Creation.nonneg
#print axioms XuGap.MagneticGrid.choose_scale
#print axioms XuGap.MagneticGrid.BlockRows.advance_budget
#print axioms XuGap.MagneticGrid.GraphPart.propagate
#print axioms XuGap.MagneticGrid.CompatibleStep.linear_step
#print axioms XuGap.MagneticGrid.CompatibleStep.quadratic_step
#print axioms XuGap.MagneticGrid.CompatibleStep.propagate
#print axioms XuGap.MagneticGrid.FineRows.start_valid
#print axioms XuGap.MagneticGrid.Blocking.next
#print axioms XuGap.MagneticGrid.Blocking.valid
#print axioms XuGap.MagneticGrid.Blocking.sides
#print axioms XuGap.MagneticGrid.Blocking.sums
#print axioms XuGap.MagneticGrid.Blocking.last_cost
#print axioms XuGap.MagneticGrid.Blocking.first_budget
#print axioms XuGap.MagneticGrid.Blocking.second_budget
#print axioms XuGap.MagneticGrid.Blocking.raw_eq
#print axioms XuGap.MagneticGrid.Blocking.raw_at
#print axioms XuGap.MagneticGrid.Blocking.stationary
