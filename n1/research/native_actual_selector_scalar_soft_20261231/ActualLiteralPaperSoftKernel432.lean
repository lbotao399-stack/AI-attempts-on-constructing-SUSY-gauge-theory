import Paper.Haar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
noncomputable section
namespace Step17Source.Occupied.Reindex.HeldHaar
open MeasureTheory Matrix
open scoped BigOperators

def literalBondPrice (v : Paper.SU2) : ℝ :=
  1-(Matrix.trace v.val).re/2

theorem literalBondPrice_continuous : Continuous literalBondPrice := by
  unfold literalBondPrice
  fun_prop

theorem literalBondPrice_cyclic (u v : Paper.SU2) :
    literalBondPrice (u*v)=literalBondPrice (v*u) := by
  unfold literalBondPrice
  change 1-(Matrix.trace (u.val*v.val)).re/2 =
    1-(Matrix.trace (v.val*u.val)).re/2
  rw [Matrix.trace_mul_comm]

def literalBondRaw (y : ℝ) (v : Paper.SU2) : ℝ :=
  Real.exp (-y*literalBondPrice v)

def literalBondZ (y : ℝ) : ℝ :=
  ∫ v:Paper.SU2,literalBondRaw y v ∂Paper.haar

theorem literalBondRaw_continuous (y : ℝ) : Continuous (literalBondRaw y) :=
  Real.continuous_exp.comp (continuous_const.mul literalBondPrice_continuous)

theorem literalBondZ_pos (y : ℝ) : 0<literalBondZ y := by
  have hI : Integrable (literalBondRaw y) Paper.haar :=
    (literalBondRaw_continuous y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold literalBondZ
  have hn : ∀ v : Paper.SU2, 0 ≤ literalBondRaw y v := fun v => (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg hn hI]
  have hS : Function.support (literalBondRaw y)=Set.univ := by
    ext v
    simp [Function.support,literalBondRaw,Real.exp_ne_zero]
  rw [hS,measure_univ]
  exact zero_lt_one

def ownerBondDensity (y : ℝ) (q v : Paper.SU2) : ℝ :=
  literalBondRaw y (v*q⁻¹)/literalBondZ y

theorem ownerBondUnit (y : ℝ) (hy : 0≤y) (q : Paper.SU2) :
    (∫ v,ownerBondDensity y q v ∂Paper.haar)=1 := by
  unfold ownerBondDensity
  rw [integral_div]
  have he : ∀v:Paper.SU2,literalBondRaw y (v*q⁻¹)=literalBondRaw y (q⁻¹*v) := by
    intro v
    unfold literalBondRaw
    rw [literalBondPrice_cyclic]
  simp_rw [he]
  rw [integral_mul_left_eq_self]
  exact div_self (literalBondZ_pos y).ne'

def ownerRosterDensity {I : Type*} [Fintype I] (y : ℝ)
    (q v : I→Paper.SU2) : ℝ :=
  ∏ i:I,ownerBondDensity y (q i) (v i)

theorem ownerRosterUnit {I : Type*} [Fintype I] (y : ℝ) (hy : 0≤y)
    (q : I→Paper.SU2) :
    (∫ v:I→Paper.SU2,ownerRosterDensity y q v
      ∂(Measure.pi fun _ : I=>Paper.haar))=1 := by
  letI : MeasureSpace Paper.SU2 :=
    {toMeasurableSpace:=inferInstance,volume:=Paper.haar}
  letI : IsProbabilityMeasure (volume : Measure Paper.SU2) := by
    change IsProbabilityMeasure Paper.haar
    infer_instance
  unfold ownerRosterDensity
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f:=fun i v=>ownerBondDensity y (q i) v)]
  change (∏ i:I,∫ v:Paper.SU2,ownerBondDensity y (q i) v ∂Paper.haar)=1
  simp only [ownerBondUnit y hy,Finset.prod_const_one]

theorem ownerGaugeKernelUnit (N : ℕ+) (y : ℝ) (hy : 0≤y)
    (q : Paper.GaugeField N) :
    (∫ v:Paper.GaugeField N,ownerRosterDensity y q v ∂Paper.gaugeMeasure N)=1 :=
  ownerRosterUnit y hy q

#print axioms literalBondPrice_cyclic
#print axioms literalBondZ_pos
#print axioms ownerBondUnit
#print axioms ownerGaugeKernelUnit
end Step17Source.Occupied.Reindex.HeldHaar

