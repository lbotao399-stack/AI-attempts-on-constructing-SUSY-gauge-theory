import SectorGap.Gaussian
import SectorGap.PairMeans

/-!
# The CumulantSectors node from separated words

The numerical hypotheses on limits refer only to the selected lattice
moments S. The sector hypothesis is an upper bound on a raw square by
another ordered word. It contains no sector short-distance limit.
-/

noncomputable section

open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap

/-- One nonempty, ordered word on the common label space. -/
structure Row where
  k : ℕ
  V : Fin (k + 1) → Label
  f : Tests (k + 1)
  ordered : TimeOrdered f

def Row.source (r : Row) (S : Schwinger) := S _ r.V r.f

def Row.eval (r : Row) (M : Mixture) (G : Family M.T.L) := moment G (M.read ∘ r.V) r.f

/-- All normalization factors are in the four test functions. -/
structure Sample where
  V : Fin 4 → Label
  dim : ∀ i, V i ∈ Label.dim 6
  h : Tests 4
  order : TimeOrdered h
  b : E4
  spatial : b 0 = 0

namespace Sample

variable (s : Sample)

def two (u : Fin 2 → Fin 4) (hu : u 0 < u 1) : Row :=
  ⟨1, s.V ∘ u, (delta s.b ∘ s.h) ∘ u, pair_order (delta_order s.order s.spatial) hu⟩

def row : Fin 7 → Row :=
  ![⟨3, s.V, delta s.b ∘ s.h, delta_order s.order s.spatial⟩,
    s.two Pairing.uncrossed.left Pairing.uncrossed.first,
    s.two Pairing.uncrossed.right Pairing.uncrossed.second,
    s.two Pairing.crossing.left Pairing.crossing.first,
    s.two Pairing.crossing.right Pairing.crossing.second,
    s.two Pairing.nested.left Pairing.nested.first,
    s.two Pairing.nested.right Pairing.nested.second]

theorem evaluate (M : Mixture) (G : Family M.T.L) :
    (fun i => (s.row i).eval M G) = seven G (M.read ∘ s.V) (delta s.b ∘ s.h) := by
  funext i
  fin_cases i <;> rfl

end Sample

/-- Values for the spatial step 3 after the bump widths have gone to zero.
K includes the scale and the two factors of the bilinear normalization.
See check_four_point.py for the ordered Wick contractions. -/
def point (K : ℂ) : Fin 7 → ℂ :=
  ![K ^ 2 * (5460853 / 150000), K * (2997 / 500), K * (2997 / 500), 0, 0,
    K * (7 / 972), K * (2997 / 500)]

theorem point_defect (K : ℂ) : defect (point K) = K ^ 2 * (108621 / 250000) := by
  simp [defect, point]
  ring

/-- Slot zero is the only row with four fields. -/
theorem Sample.fields (s : Sample) (i : Fin 7) :
    (s.row i).k + 1 = if i = 0 then 4 else 2 := by
  fin_cases i <;> rfl

/-- One bound on the square of a raw word, tested on arbitrary sectors.
The intended control is the translated, reflected double. -/
structure Control (M : Mixture) (S : Schwinger) (w : ℕ → Row) (c : ℂ) where
  row : ℕ → ℕ → Row
  r : ℕ → ℝ
  size : ∀ q t, (row q t).k + 1 = 2 * ((w q).k + 1)
  second : ∀ t, Tendsto (fun q => ((row q t).source S).re) atTop (𝓝 (r t))
  far : Tendsto r atTop (𝓝 (‖c‖ ^ 2))
  square : ∀ (F : Sector M.T), Wightman F.theory →
    ∀ G : Family M.T.L, (∀ k V, Continues F.theory V (G k V)) →
      ∀ q t, ‖(w q).eval M G‖ ^ 2 ≤ ((row q t).eval M G).re

theorem Control.estimate {M : Mixture} {S : Schwinger} {w : ℕ → Row} {c : ℂ}
    (d : Control M S w c)
    (first : Tendsto (fun q => (w q).source S) atTop (𝓝 c))
    (D : Decomposition M.T) (G : D.Λ → Family M.T.L)
    (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
      ∀ k V, Continues (D.F a).theory V (G a k V))
    (avg : ∀ r : Row, Integrable (fun a => r.eval M (G a)) D.μ ∧
      (∫ a, r.eval M (G a) ∂D.μ) = r.source S) :
    ReflectionEstimate D.μ (fun q a => (w q).eval M (G a)) c := by
  refine ⟨fun q => (avg (w q)).1, first.congr (fun q => (avg (w q)).2.symm), ?_⟩
  refine ⟨fun q t a => ((d.row q t).eval M (G a)).re, d.r,
    fun q t => (avg (d.row q t)).1.re, fun q t => ?_, fun t => ?_, d.far⟩
  · exact laws.mono fun a ha => d.square (D.F a) ha.1 (G a) ha.2 q t
  · refine (d.second t).congr fun q => ?_
    obtain ⟨hi, he⟩ := avg (d.row q t)
    have eq := integral_re (𝕜 := ℂ) hi
    rw [he] at eq
    exact eq.symm

/-- Use a single positive width. Only active slots require controls. -/
structure Separated (M : Mixture) (S : Schwinger) (active : Fin 7 → Prop) where
  sample : ℕ → Sample
  c : Fin 7 → ℂ
  K : ℂ
  nz : K ≠ 0
  close : ‖defect c - defect (point K)‖ ≤ ‖K ^ 2‖ / 6
  first : ∀ i, Tendsto (fun q => ((sample q).row i).source S) atTop (𝓝 (c i))
  control : ∀ i, active i → Control M S (fun q => (sample q).row i) (c i)

variable {M : Mixture} {S : Schwinger} {active : Fin 7 → Prop}

theorem Separated.witness (s : Separated M S active) :
    ‖s.K ^ 2‖ / 4 < ‖defect s.c‖ ∧ defect s.c ≠ 0 := by
  have h := (norm_sub_norm_le (defect (point s.K)) (defect s.c))
  rw [norm_sub_rev] at h
  have d : ‖defect (point s.K)‖ = ‖s.K ^ 2‖ * (108621 / 250000) := by
    rw [point_defect, norm_mul]
    norm_num [norm_div]
  have p : 0 < ‖s.K ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero _ s.nz)
  have lt : ‖s.K ^ 2‖ / 4 < ‖defect s.c‖ := by linarith [s.close]
  exact ⟨lt, norm_pos_iff.mp ((by positivity : 0 < ‖s.K ^ 2‖ / 4).trans lt)⟩

namespace Separated

variable (s : Separated M S active) (D : Decomposition M.T) (G : D.Λ → Family M.T.L)

def obs (i : Fin 7) (q : ℕ) (a : D.Λ) : ℂ :=
  ((s.sample q).row i).eval M (G a)

variable
    (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
      ∀ k V, Continues (D.F a).theory V (G a k V))
    (avg : ∀ r : Row, Integrable (fun a => r.eval M (G a)) D.μ ∧
      (∫ a, r.eval M (G a) ∂D.μ) = r.source S)

include avg in
theorem mean (i) :
    Tendsto (fun q => ∫ a, s.obs D G i q a ∂D.μ) atTop (𝓝 (s.c i)) :=
  (s.first i).congr (fun q => (avg ((s.sample q).row i)).2.symm)

include laws avg in
theorem estimate (i) (hi : active i) : ReflectionEstimate D.μ (s.obs D G i) (s.c i) :=
  (s.control i hi).estimate (s.first i) D G laws avg

include laws in
theorem test (dim : M.T.dim 6 = (Label.dim 6).map M.read) :
    ∀ᵐ a ∂D.μ, GaussFour (D.F a).theory → ∀ q, defect (fun i => s.obs D G i q a) = 0 := by
  filter_upwards [laws] with a ha
  intro ga q
  change defect (fun i => ((s.sample q).row i).eval M (G a)) = 0
  rw [(s.sample q).evaluate]
  refine gauss_euclid ha.1 ga ha.2 (fun i => ?_) (s.sample q).spatial (s.sample q).order
  change M.read ((s.sample q).V i) ∈ M.T.dim 6
  rw [dim]
  exact Submodule.mem_map_of_mem ((s.sample q).dim i)

end Separated

/-- Keep the original selection in all averages. -/
theorem averages (P : Programme) (c4 : SectorContinuation) (tie : P.Tie)
    (fields : P.FieldOperators) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (stress : P.StressTranslates)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    (D : Decomposition (P.limit s).T) (hD : Decomposes D) :
    ∃ G : D.Λ → Family (P.limit s).T.L,
      (∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
        ∀ k V, Continues (D.F a).theory V (G a k V)) ∧
      ∀ r : Row, Integrable (fun a => r.eval (P.limit s) (G a)) D.μ ∧
        (∫ a, r.eval (P.limit s) (G a) ∂D.μ) = r.source s.S := by
  have ops : Operators (P.limit s).T :=
    ⟨(fields s).2, loc s e, (lor s e).2, (susy s e).2, stress s e⟩
  obtain ⟨G, hg, ho⟩ := c4 _ (fields s).1 ops D hD
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [hD.operators, hD.unique, hg] with a o u c
    refine ⟨?_, c⟩
    exact { o.fields, o.locality, o.relativity with
      vacuum_unique := u
      rot_dim := (lor s e).1.rot_dim }
  · intro r
    obtain ⟨hi, he⟩ := ho _ _ _ (tie.continues s _ r.V) r.f r.ordered
    exact ⟨hi, he.trans (tie.euclidean s r.k r.V r.f r.ordered).symm⟩

/-- Use all seven controls to reach the almost-everywhere node. -/
def TestsFor (P : Programme) (active : Fin 7 → Prop) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → Nonempty (Separated (P.limit s) s.S active)

abbrev SeparatedWords (P : Programme) := TestsFor P (fun _ => True)
abbrev FourTests (P : Programme) := TestsFor P (fun i => i ≠ 0)

/-- Every full-measure set contains at least one qualifying sector. -/
def Occurs (P : Programme) (p : Theory → Prop) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D →
    ∀ good : D.Λ → Prop, (∀ᵐ a ∂D.μ, good a) → ∃ a, good a ∧ p (D.F a).theory

theorem cumulantSectors (P : Programme) (c4 : SectorContinuation) (tie : P.Tie)
    (fields : P.FieldOperators) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (stress : P.StressTranslates) (words : SeparatedWords P) :
    P.CumulantSectors := by
  intro s e D hD
  haveI := D.prob
  obtain ⟨G, laws, avg⟩ := averages P c4 tie fields loc lor susy stress s e D hD
  obtain ⟨w⟩ := words s e
  exact exclude_gauss (fun i => w.estimate D G laws avg i trivial) w.witness.2
    (w.test D G laws (tie.dim s 6))

theorem one_nonfree (P : Programme) (c4 : SectorContinuation) (tie : P.Tie)
    (fields : P.FieldOperators) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (stress : P.StressTranslates) (running : P.RunningSectors)
    (words : FourTests P) : Occurs P Nonfree := by
  intro s e D hD good full
  haveI := D.prob
  obtain ⟨G, laws, avg⟩ := averages P c4 tie fields loc lor susy stress s e D hD
  obtain ⟨w⟩ := words s e
  obtain ⟨a, ⟨ha, hr⟩, ng⟩ := one_exception (w.estimate D G laws avg) (w.mean D G avg 0)
    w.witness.2 (w.test D G laws (tie.dim s 6)) (full.and (running s e D hD))
  exact ⟨a, ha, ng, hr.not_majoranaPair, hr.not_canonical⟩

end SectorGap

#print axioms SectorGap.point_defect
#print axioms SectorGap.Separated.witness
#print axioms SectorGap.cumulantSectors
#print axioms SectorGap.one_nonfree
