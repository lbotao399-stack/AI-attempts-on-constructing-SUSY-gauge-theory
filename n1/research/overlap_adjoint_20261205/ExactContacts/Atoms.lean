import ExactContacts.Edges

/-! # Exact finite representation of the complex pair, including its divisor -/

noncomputable section
open scoped ComplexOrder
open MeasureTheory GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open MagneticVacuum
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (i N : ℕ)

abbrev Pairs (n : ℕ) := Site (2*n) × Site (2*n)

def locations (p : Pairs (X.size N)) := (X.pos N p.1,X.pos N p.2)

def atom (p : Pairs (X.size N)) : ℝ :=
  (X.Z i N * P.tr.a N)^2 *
    edge (P.tr.β i N) (Magnetic.fold p.1) (Magnetic.fold p.2) /
    (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem atom_nonneg (p : Pairs (X.size N)) : 0 ≤ atom X i N p :=
  div_nonneg (mul_nonneg (scale_pos X i N).le
    (edge_nonneg (X.lattice N) _ _ _)) (original_pos X i N).le

theorem atom_diag {p : Pairs (X.size N)} (a : Magnetic.fold p.1 = Magnetic.fold p.2) :
    atom X i N p = 0 := by simp [atom,a,edge_zero]

variable {X} {f g : Test}

theorem integrate_edges (s : SepP X.d [f,g]) :
    (∫ U, density X i N f g U ∂linkMeasure (X.size N)) =
    ∑ p : Pairs (X.size N), f (X.pos N p.1) * g (X.pos N p.2) *
      (edge (P.tr.β i N) (Magnetic.fold p.1) (Magnetic.fold p.2) : ℂ) := by
  letI : IsProbabilityMeasure (linkMeasure (X.size N)) := by unfold linkMeasure; infer_instance
  let D (p : Pairs (X.size N)) (U : Config (X.size N)) :=
    f (X.pos N p.1) * g (X.pos N p.2) *
      edgeDensity (P.tr.β i N) (Magnetic.fold p.1) (Magnetic.fold p.2) U
  have w (U : Config (X.size N)) : density X i N f g U = ∑ p, D p U := by
    rw [edgeExpansion i N s,Fintype.sum_prod_type (fun p => D p U)]
  have r (p : Pairs (X.size N)) (_ : p ∈ Finset.univ) :
      Integrable (D p) (linkMeasure (X.size N)) :=
    ((edge_continuous _ _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [w]
  rw [integral_finset_sum _ r]
  simp only [D,integral_const_mul,edge_eq (X.lattice N)]

theorem pair_atoms {i : ℕ} (h : Matched X i) (s : SepP X.d [f,g]) :
    X.pair i N f g = ∑ p : Pairs (X.size N),
      f (locations X N p).1 * g (locations X N p).2 * (atom X i N p : ℂ) := by
  change MagneticVacuum.numerator X i N (f,g) / _ = _
  rw [numerator_aligned N h s,divisor X i N]
  unfold Magnetic.integral
  simp only [density_eq,integral_const_mul,integrate_edges i N s,Finset.mul_sum,
    Finset.sum_div,locations,atom,Complex.ofReal_div,Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem pair_real_atoms {i : ℕ} (h : Matched X i) (t : Profiles X.d f g) :
    (X.pair i N f g).re = ∑ p : Pairs (X.size N),
      (f (locations X N p).1).re * (g (locations X N p).2).re * atom X i N p := by
  rw [pair_atoms N h t.sep,Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Complex.mul_re,← (Complex.nonneg_iff.mp (t.left _)).2,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero]

end ExactContacts.Marked
