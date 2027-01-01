import ExactContacts.EvenReading
import ExactContacts.EvenPatch
import ExactContacts.TraceDensity

/-!
# Uniform relative error before integrating the complement determinant
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {h k : C(UnitBox,ℝ)} {ε ρ β : ℝ} {x y : CellSpace} (p : PatchChoice)
variable (b : Geometry) (t : Accurate p.s h k ε ρ b.n) (f : FixedLines p.s x y)
  (r : 0 < ρ) (a : 0 ≤ β)

def sampledPair (h k : C(UnitBox,ℝ)) (β : ℝ) (U : Config n) : ℂ :=
  (twistedGauge β U : ℂ) *
    barePair (plusKet n) (fineKet U) (sampleBox n h) (sampleBox n k) 1

theorem sampled_continuous (h k : C(UnitBox,ℝ)) (β : ℝ) :
    Continuous (sampledPair (n:=b.n) h k β) := by
  have e (A : Config b.n) : sampledPair h k β A =
      ((∑ i : Point b.n, ∑ j : Point b.n, sampleBox b.n h i.1 * sampleBox b.n k j.1 *
        linkEntry β i j A : ℝ) : ℂ) := by
    rw [sampledPair,reading_sum,one_pow,one_mul,← Complex.ofReal_mul]
    simp only [linkEntry,Finset.mul_sum,mul_left_comm (twistedGauge β A)]
  rw [funext e]
  exact Complex.continuous_ofReal.comp (continuous_finset_sum _ fun _ _ =>
    continuous_finset_sum _ fun _ _ => continuous_const.mul (entry_continuous b β _ _))

variable {A : Config b.n}
  (q : A ∈ patch (XuGap.MagneticGrid.reference p.s.ε b.n) (ρ/(b.n:ℝ)))

include t r a q in
theorem sector_positive : 0 < sectorDensity β A := by
  have e := patch_gauge t.margin q a
  have d := magnetic_reachable e.ne'
  exact mul_pos ((gauge_eq β A).symm ▸ e)
    ((positive_mass_iff d).mpr (patch_kernel r t.size t.margin q).1)

include t f r a q in
theorem relative_reading :
    0 < unitMass (Magnetic.overlap A) ∧
    ‖barePair (plusKet b.n) (fineKet A) (sampleBox b.n h) (sampleBox b.n k) 1 /
      (unitMass (Magnetic.overlap A):ℂ) - continuumPair h k x y‖ < ε := by
  have e := (gauge_eq β A).trans_ne (patch_gauge t.margin q a).ne'
  obtain ⟨m,_,_,_,g,w⟩ := Accurate.reading p b t f r.le q e
  have c := complementCost_pos p.p.le p.s
  have d : 0 < unitMass (Magnetic.overlap A) := lt_of_lt_of_le (by positivity) m
  refine ⟨d,?_⟩
  rw [w,Complex.ofReal_one,one_pow,one_mul,mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr d.ne')]
  exact g

include t f r a q in
theorem weighted_error :
    ‖sampledPair h k β A - (sectorDensity β A:ℂ) * continuumPair h k x y‖ <
        sectorDensity β A * ε := by
  obtain ⟨d,u⟩ := relative_reading p b t f r a q
  have y₀ := sector_positive p b t r a q
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left u y₀)
  conv_rhs =>
    lhs
    rw [← Real.norm_of_nonneg y₀.le,← Complex.norm_real]
  rw [← norm_mul]
  congr 1
  rw [mul_sub,sectorDensity,Complex.ofReal_mul,mul_assoc _ _ (_ / _),
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr d.ne')]
  rfl

end ExactContacts.Marked
