import PhysicalSector.Differentiated
import PhysicalSector.Probes

/-! A signed finite combination on A. Only its iterated limit must
be nonnegative. The cutoff is taken first, at fixed period. -/
noncomputable section
open Filter GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology ComplexConjugate
namespace PhysicalSector

variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger} {G : Points}
    {o : Ops} {k : ℕ} {f : Fin k → Test}

theorem two_limits {Y : Type*} [PseudoMetricSpace Y] {x : ℕ → ℕ → Y}
    {y : ℕ → Y} {z : Y}
    (inner : ∀ᶠ i in atTop, Tendsto (x i) atTop (𝓝 (y i)))
    (outer : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun m : ℕ × ℕ => x m.1 m.2) (atTop.curry atTop) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_curry_iff.mpr ?_
  filter_upwards [inner, Metric.tendsto_nhds.mp outer _ (half_pos he)] with i hi ho
  filter_upwards [Metric.tendsto_nhds.mp hi _ (half_pos he)] with N hN
  exact (dist_triangle _ (y i) _).trans_lt ((add_lt_add hN ho).trans_eq (add_halves ε))

theorem lattice_word (a : LimitIs R S) (V : Fin k → Label) (hf : TimeOrdered f) :
    Tendsto (fun m : ℕ × ℕ => R.corr m.1 m.2 V f) (atTop.curry atTop) (𝓝 (S k V f)) := by
  obtain ⟨box, lim⟩ := a
  exact two_limits (x := fun i N => R.corr i N V f) (y := fun i => box i k V f)
    (lim k V f hf).1 (lim k V f hf).2

def source_error (R : Renormalization tr) (o : Ops) (W V : Label) (f : Fin 2 → Test)
    (z : ℂ) (i N : ℕ) : ℝ :=
  let B := ![W, V]
  let g := differentiated f
  (R.corr i N (reflected o.star B) (reflected adjoint g)).re + ‖z‖^2 +
    2 * (R.corr i N B g * conj z).re

def mixed_error (S : Schwinger) (o : Ops) (W V : Label) (f : Fin 2 → Test) (z : ℂ) : ℝ :=
  let B := ![W, o.der 0 V]
  (S 4 (reflected o.star B) (reflected adjoint f)).re + ‖z‖^2 -
    2 * (S 2 B f * conj z).re

theorem source_limit (a : LimitIs R S) (h : PointClauses S G o) (rf : ReflectionClauses S G o)
    (d : DerivativeClause G o) {f : Fin 2 → Test} (hf : Later f) (W V : Label) (z : ℂ) :
    Tendsto (fun m : ℕ × ℕ => source_error R o W V f z m.1 m.2)
      (atTop.curry atTop) (𝓝 (mixed_error S o W V f z)) := by
  have two := lattice_word a ![W, V] (differentiated_later hf).1
  have four := lattice_word a (reflected o.star ![W, V]) (reflected_ordered (differentiated_later hf))
  rw [pair_by_parts h d hf] at two
  rw [four_by_parts h rf d hf] at four
  have e := (((Complex.continuous_re.tendsto _).comp four).add_const (‖z‖^2)).add (((Complex.continuous_re.tendsto _).comp (two.mul_const (conj z))).const_mul 2)
  simpa only [Function.comp_def, neg_mul, Complex.neg_re, mul_neg, ← sub_eq_add_neg, source_error, mixed_error] using e

#print axioms PhysicalSector.two_limits
#print axioms PhysicalSector.lattice_word
#print axioms PhysicalSector.source_error
#print axioms PhysicalSector.mixed_error
#print axioms PhysicalSector.source_limit
end PhysicalSector
