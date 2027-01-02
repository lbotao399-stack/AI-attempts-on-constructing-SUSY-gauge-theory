import ExactContacts.TreeQuotient

/-!
# Exact tree powers for the magnetic numerator and vacuum
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) {β ρ : ℝ} (q : 0 ≤ β) (h : 0 < ρ)
    (g : (0+4*ρ*b.n)*(b.n:ℝ)⁻¹^2 ≤ 1/960)
    (v : flatLate (meshCost 0 ρ b.n) vacuumPath b.n)

include q h g v in
theorem tree_empty :
    linkFraction (ρ/b.n)^(3*b.n^4+1) *
      (gaugeFloor b.n β (0+4*ρ*b.n) * emptyFloor b.n) ≤
      (Magnetic.vacuum b.n β 0).re := by
  have hn : 0 < (b.n:ℝ) := by exact_mod_cast NeZero.pos b.n
  rw [vacuum_on_links b.even]
  refine tree_floor (1 : Config b.n) _ (vacuum_integrable q)
    (fun A => mul_nonneg (gauge_positive _ A) (empty_bound _).1)
    (fun z A => vacuum_invariant b z A β) (by positivity) ?_
  intro A t
  have w := gauge_margin q g (expanded_chart (flat_chart _) t)
  have p := (gaugeFloor_pos _ _ _).trans_le w
  exact mul_le_mul w (flat_ball h.le p.ne' t v) (empty_floor_pos _).le p.le

open scoped ComplexOrder
variable {P : Programme} {X : Xi.Auxiliary P} {f k : GoT.Test} {R : ℝ} {M : ℕ}
    (p : PatchChoice) (i N : ℕ)
    (t : Profiles X.d f k) (w : Regularity.commonLower (folded X.d f) (folded X.d k) R)
    (m : 0 < M)
    (z : Accurate p.s (folded X.d f) (folded X.d k) (R/2) (M:ℝ)⁻¹ (X.size N))

def treeMass (X : Xi.Auxiliary P) (p : PatchChoice) (M : ℕ) (R : ℝ) (i N : ℕ) :=
  linkFraction ((M:ℝ)⁻¹/X.size N)^(3*(X.size N)^4 + 1) *
    (gaugeFloor (X.size N) (P.tr.β i N) (chartPrice p.s+4*(M:ℝ)⁻¹*X.size N) *
      twoFloor p (X.size N) (X.Z i N * P.tr.a N) R)

include t in
theorem integrand_eq (d : 2*X.d ≤ P.tr.side i) (U : Config (X.size N)) :
    (X.Z i N * P.tr.a N)^2 * (density X i N f k U).re = (originalDensity X i N f k U).re := by
  rw [originalDensity,aligned_pair X d N f (t.sep.1 f (by simp)).2,
    aligned_pair X d N k (t.sep.1 k (by simp)).2,density_eq,Complex.re_ofReal_mul]

include t w m z in
theorem tree_numerator (d : 2*X.d ≤ P.tr.side i) :
    treeMass X p M R i N ≤ (X.Z i N * P.tr.a N)^2 * total X i N f k := by
  have hn : 0 < (X.size N:ℝ) := by exact_mod_cast NeZero.pos (X.size N)
  have e := gaugeFloor_pos (X.size N) (P.tr.β i N) (chartPrice p.s+4*(M:ℝ)⁻¹*X.size N)
  have a := two_floor_pos p (X.size N) (mul_pos (X.Z_pos i N) (P.tr.a_pos N)) w.1
  rw [total,← integral_const_mul]
  refine tree_floor (XuGap.MagneticGrid.reference p.s.ε (X.size N))
    _ ((finite X i N f k).const_mul _) (fun U => mul_nonneg (scale_pos X i N).le
      (Complex.nonneg_iff.mp (density_nonnegative i N t U)).1) ?_ (by positivity) ?_
  · intro G U
    rw [integrand_eq i N t d,integrand_eq i N t d,physical_invariant t d]
  intro U h₀
  have c := gauge_margin (P.tr.β_nonneg i N) z.margin (expanded_chart (reference_chart p.s _) h₀)
  have v₀ := e.trans_le c
  have y := congrArg Complex.re (native_density t i N U)
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul] at y
  exact (mul_le_mul c (local_numerator p i N w z h₀ v₀.ne') a.le v₀.le).trans_eq y

end ExactContacts.Marked
