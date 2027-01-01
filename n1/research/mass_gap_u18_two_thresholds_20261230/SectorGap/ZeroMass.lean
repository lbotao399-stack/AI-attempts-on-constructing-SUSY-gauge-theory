import LatticeDag.Xi
import SectorGap.Running
import SectorGap.Collision

/-!
# The same tests at residual mass and at zero mass

Use the ordinary separated words supplied by MassZero. At a fixed
mollifier, scale and separation the test is fixed. Even the two indices of
a further subsequence can depend on the test. The conclusion is about
the original selection, not about a replacement for it.
-/

noncomputable section

open Filter GoT LatticeGap LatticeGap.Xi
open LatticeDag.Xi

namespace SectorGap

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R}

def Row.word (w : Row) : Word Label := List.ofFn fun i => (w.V i, w.f i)

theorem Row.separated (w : Row) : SepA (tests w.word) := by
  simpa only [Row.word, tests, List.map_ofFn, Function.comp_def] using TimeOrdered.sepA w.ordered

theorem Row.limit (P : Programme) (s : Selection P.R) (w : Row) :
    IterLim (fun i N => corrA P.R (s.p i) (s.c N) w.word) (w.source s.S) := by
  obtain ⟨B, hB⟩ := s.limit
  obtain ⟨a, b⟩ := hB _ w.V w.f w.ordered
  refine ⟨fun i => B i _ w.V w.f, ?_, b⟩
  simp only [Row.word, corrA_ofFn]
  exact a

/-- A fixed row at zero mass. Tiny does not require a limit at each
fixed period. A further pair of cofinal indices is allowed. -/
def Row.atZero (w : Row) (X : Auxiliary P) (s : Selection P.R) (c : ℂ) : Prop :=
  ∃ d e : ℕ → ℕ, StrictMono d ∧ StrictMono e ∧
    Tiny fun i N => corr0 X (s.p (d i)) (s.c (e N)) w.word - c

theorem tiny_unique {F : ℕ → ℕ → ℂ} {a b : ℂ} (ha : Tiny fun i N => F i N - a)
    (hb : Tiny fun i N => F i N - b) : a = b := by
  apply eq_of_tiny (iterLim_const a) (iterLim_const b)
  intro ε he
  filter_upwards [ha _ (half_pos he), hb _ (half_pos he)] with i hi hj
  filter_upwards [hi, hj] with N h k
  calc
    ‖a - b‖ = ‖(F i N - b) - (F i N - a)‖ := by rw [sub_sub_sub_cancel_left]
    _ ≤ ‖F i N - b‖ + ‖F i N - a‖ := norm_sub_le _ _
    _ < ε := by linarith

/-- The comparison fixes the value of every such row. Conversely the
chosen nested limit is a value at zero mass without further thinning. -/
theorem Row.atZero_iff (w : Row) (mass : MassZero X) (s : Selection P.R) (c : ℂ) :
    w.atZero X s c ↔ w.source s.S = c := by
  have same := (mass s w.word w.separated).add (tiny_of_iterLim (w.limit P s))
  simp only [sub_add_sub_cancel] at same
  constructor
  · rintro ⟨q, e, hq, he, h⟩
    exact tiny_unique (same.sub hq he) h
  · rintro rfl
    exact ⟨id, id, strictMono_id, strictMono_id, same⟩

def Control.fromZero {S : Schwinger} {w : ℕ → Row} {c : ℂ}
    (d : Control (P.limit s) S w c) (X : Auxiliary P) : Prop :=
  ∀ q t, (d.row q t).atZero X s ((d.row q t).source S)

def Control.transport {S : Schwinger} {w : ℕ → Row} {c : ℂ}
    (d : Control (P.limit s) S w c) (mass : MassZero X) (h : d.fromZero X) :
    Control (P.limit s) s.S w c where
  row := d.row
  r := d.r
  size := d.size
  second := fun t => (d.second t).congr fun q => congrArg Complex.re
    (((d.row q t).atZero_iff mass s _).mp (h q t)).symm
  far := d.far
  square := d.square

/-- Need only seven sample words and the active controls. No comparison
is needed here on coincident profiles. -/
def MasslessTests (X : Auxiliary P) (active : Fin 7 → Prop) : Prop :=
  ∀ (s : Selection P.R), EnergyZero (P.limit s).T →
    ∃ (S : Schwinger) (d : Separated (P.limit s) S active),
      (∀ i q, ((d.sample q).row i).atZero X s (((d.sample q).row i).source S)) ∧
      (∀ i hi, (d.control i hi).fromZero X)

theorem masslessTests_iff (mass : MassZero X) (active : Fin 7 → Prop) :
    MasslessTests X active ↔ TestsFor P active := by
  constructor
  · intro h s e
    obtain ⟨S, d, sample, control⟩ := h s e
    refine ⟨⟨d.sample, d.c, d.K, d.nz, d.close, ?_,
      fun i hi => (d.control i hi).transport mass (control i hi)⟩⟩
    intro i
    exact (d.first i).congr fun q =>
      ((((d.sample q).row i).atZero_iff mass s _).mp (sample i q)).symm
  · intro h s e
    obtain ⟨d⟩ := h s e
    exact ⟨s.S, d, fun i q => (((d.sample q).row i).atZero_iff mass s _).mpr rfl,
      fun i hi q t => (((d.control i hi).row q t).atZero_iff mass s _).mpr rfl⟩

/-- In the two-point argument it suffices to know these two- and four-slot
rows at zero mass, including the reflected trace tests. -/
def MasslessRunning (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R), EnergyZero (P.limit s).T →
    ∃ (S : Schwinger) (d : Running (P.limit s) S),
      (∀ j i q, (d.w j i q).atZero X s ((d.w j i q).source S)) ∧
      (∀ j i, (d.control j i).fromZero X)

theorem masslessRunning_iff (mass : MassZero X) : MasslessRunning X ↔ RunningTests P := by
  constructor
  · intro h s e
    obtain ⟨S, d, sample, control⟩ := h s e
    refine ⟨⟨d.V, d.dim, d.r, d.s, d.small_r, d.small_s, d.shrink, d.ratio, d.L, d.det,
      d.block, d.w, d.arity, d.c, d.z, d.point, d.mollify, ?_,
      fun j i => (d.control j i).transport mass (control j i), d.interior⟩⟩
    intro j i
    exact (d.first j i).congr fun q => (((d.w j i q).atZero_iff mass s _).mp (sample j i q)).symm
  · intro h s e
    obtain ⟨d⟩ := h s e
    exact ⟨s.S, d, fun j i q => ((d.w j i q).atZero_iff mass s _).mpr rfl,
      fun j i q t => (((d.control j i).row q t).atZero_iff mass s _).mpr rfl⟩

/-- Compare exactly the rows used in the collision test. -/
def MasslessCollision (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R), EnergyZero (P.limit s).T →
    ∃ (S : Schwinger) (d : CollisionTests (P.limit s) S),
      (∀ j i q, ((d.trial j q).pair i).atZero X s (((d.trial j q).pair i).source S)) ∧
      (∀ j i, (d.control j i).fromZero X) ∧
      (∀ j q, ((d.trial j q).mixed).atZero X s (((d.trial j q).mixed).source S)) ∧
      (∀ j q, ((d.trial j q).shape.row 0).atZero X s (((d.trial j q).shape.row 0).source S))

theorem masslessCollision_iff (mass : MassZero X) : MasslessCollision X ↔ CollisionWords P := by
  constructor
  · intro h s e
    obtain ⟨S, d, pair, ctl, mix, four⟩ := h s e
    have hp j i q := (((d.trial j q).pair i).atZero_iff mass s _).mp (pair j i q)
    refine ⟨⟨d.trial, d.c, d.z, d.visible, d.small, d.limit,
      fun j i => (d.first j i).congr fun q => (hp j i q).symm,
      fun j i => (d.control j i).transport mass (ctl j i), d.positive, d.r, ?_, d.vanish⟩⟩
    intro j
    refine (d.compare j).congr fun q => ?_
    have hr := hp j 0 q
    simp only [Collision.pair, if_true] at hr
    unfold Collision.price
    rw [hr, (((d.trial j q).mixed).atZero_iff mass s _).mp (mix j q),
      (((d.trial j q).shape.row 0).atZero_iff mass s _).mp (four j q)]
  · intro h s e
    obtain ⟨d⟩ := h s e
    exact ⟨s.S, d,
      fun j i q => (((d.trial j q).pair i).atZero_iff mass s _).mpr rfl,
      fun j i q t => (((d.control j i).row q t).atZero_iff mass s _).mpr rfl,
      fun j q => (((d.trial j q).mixed).atZero_iff mass s _).mpr rfl,
      fun j q => (((d.trial j q).shape.row 0).atZero_iff mass s _).mpr rfl⟩

end SectorGap

#print axioms SectorGap.Row.atZero_iff
#print axioms SectorGap.masslessTests_iff
#print axioms SectorGap.masslessRunning_iff
#print axioms SectorGap.masslessCollision_iff
