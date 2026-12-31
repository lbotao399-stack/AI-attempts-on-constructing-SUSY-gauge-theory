import ActualU01SharpPhysicalFailureBorel432
import XuGap.PartitionPositive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual original undivided U02 positive vacuum gives a strictly
positive original sharp-cutoff denominator for each real z≥0 and η>0.
The open flat-good set is common to every z, including z=0.
No uniform lower bound across stages or connected estimate is asserted. -/
namespace XuGap
noncomputable section
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualNativeCollarCompensatedStartup OriginalMeasure

def actualU01SharpRealVacuumIntegrand432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(U:r.gaugeConfig):ℝ:=
  OriginalMeasure.weight r U*z^(actualOldStartupFailed432 η U).card

theorem actualU01SharpRealVacuumIntegrandCast432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(U:r.gaugeConfig):
    (actualU01SharpRealVacuumIntegrand432 r η z U:ℂ)=
      actualU01SharpVacuumDensity432 r U*
        (z:ℂ)^(actualOldSharpCount432 η U).val:=by
  simp only [actualU01SharpRealVacuumIntegrand432,Complex.ofReal_mul,
    Complex.ofReal_pow,OriginalMeasure.weight_cast,actualU01SharpVacuumDensity432,
    actualOldSharpCount432]

theorem actualU01SharpVacuumIntegrable432 (r:ActualU1FiniteRegulator):
    Integrable (actualU01SharpVacuumDensity432 r) (linkMeasure r.geometry.n):=
  actualU1_vacuum_integrable r

theorem actualU01SharpSourceIntegrable432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)
    (h:∀j:Fin q.degree,∃f:r.gaugeConfig→r.slots→ℂ,Continuous f ∧
      ∀U:r.gaugeConfig,gaugeDensity r.beta U≠0→q.rows U j=f U):
    Integrable (actualU01SharpSourceDensity432 r q) (linkMeasure r.geometry.n):=
  actualU1_numerator_integrable_of_row_representatives r q h

theorem actualU01SharpRealVacuumIntegrable432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    Integrable (actualU01SharpRealVacuumIntegrand432 r η z)
      (linkMeasure r.geometry.n):=by
  have hc:=actualOldSharpCountFactorIntegrable432 η
    (actualU01SharpVacuumDensity432 r) (actualU01SharpVacuumIntegrable432 r)
    (actualOldSharpPhysicalCountPartBorel432 η) (fun j=>(z:ℂ)^j.val)
  simpa only [←actualU01SharpRealVacuumIntegrandCast432,
    Complex.ofReal_re] using hc.re

theorem actualU01SharpRealVacuumIntegralCast432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    actualOldSharpComplexIntegral432 η
      (actualU01SharpVacuumDensity432 r) (z:ℂ)=
      (∫U:r.gaugeConfig,actualU01SharpRealVacuumIntegrand432 r η z U
        ∂linkMeasure r.geometry.n :ℝ):=by
  unfold actualOldSharpComplexIntegral432
  simp_rw [←actualU01SharpRealVacuumIntegrandCast432]
  rw [integral_complex_ofReal]

/-- Honest open-good neighborhood: every physical face has
strict chord less than η, and the literal original U02 weight is positive. -/
def actualU01SharpFlatGoodOpen432
    (r:ActualU1FiniteRegulator)(η:ℝ):Set r.gaugeConfig:=
  {U|0<OriginalMeasure.weight r U} ∩
    ⋂p:OldPlaquetteIndex r.geometry.n,
      {U|Real.sqrt (actualChordSquared (plaquette U p.1 p.2.1 p.2.2))<η}

theorem actualU01SharpFlatGoodIsOpen432
    (r:ActualU1FiniteRegulator)(η:ℝ):
    IsOpen (actualU01SharpFlatGoodOpen432 r η):=by
  unfold actualU01SharpFlatGoodOpen432
  refine (isOpen_lt continuous_const (OriginalMeasure.weight_continuous r)).inter ?_
  apply isOpen_iInter_of_finite
  intro p
  exact isOpen_lt (actualOldSharpPhysicalChordContinuous432 p) continuous_const

theorem actualU01SharpFlatGoodOne432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η):
    (1:r.gaugeConfig)∈actualU01SharpFlatGoodOpen432 r η:=by
  refine ⟨OriginalMeasure.flat_weight r,?_⟩
  apply Set.mem_iInter.mpr
  intro p
  change Real.sqrt (actualChordSquared (plaquette (1:r.gaugeConfig)
    p.1 p.2.1 p.2.2))<η
  simpa [actualChordSquared,plaquette,Pi.one_apply,fund_one,traceReal,
    Matrix.trace_one] using hη

theorem actualU01SharpFlatGoodNoFail432
    (r:ActualU1FiniteRegulator)(η:ℝ)(U:r.gaugeConfig)
    (hU:U∈actualU01SharpFlatGoodOpen432 r η):
    actualOldStartupFailed432 η U=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hgood:=Set.mem_iInter.mp hU.2 p
  have hbad:η<Real.sqrt (actualChordSquared
      (plaquette U p.1 p.2.1 p.2.2)):=(Finset.mem_filter.mp hp).2.2
  exact (not_lt_of_ge (le_of_lt hgood)) hbad

theorem actualU01SharpRealVacuumIntegralPositive432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(hη:0<η)(hz:0≤z):
    0<∫U:r.gaugeConfig,actualU01SharpRealVacuumIntegrand432 r η z U
      ∂linkMeasure r.geometry.n:=by
  have hn:(∀U:r.gaugeConfig,0≤actualU01SharpRealVacuumIntegrand432 r η z U):=
    fun U=>mul_nonneg (OriginalMeasure.weight_nonneg r U) (pow_nonneg hz _)
  apply (integral_pos_iff_support_of_nonneg hn
    (actualU01SharpRealVacuumIntegrable432 r η z)).2
  letI:=OriginalMeasure.links_full r.geometry.n
  have hopen:=actualU01SharpFlatGoodIsOpen432 r η
  have hnonempty:(actualU01SharpFlatGoodOpen432 r η).Nonempty:=
    ⟨1,actualU01SharpFlatGoodOne432 r η hη⟩
  have hpos:0<linkMeasure r.geometry.n (actualU01SharpFlatGoodOpen432 r η):=
    hopen.measure_pos _ hnonempty
  have hsub:actualU01SharpFlatGoodOpen432 r η⊆
      Function.support (actualU01SharpRealVacuumIntegrand432 r η z):=by
    intro U hU
    have he:=actualU01SharpFlatGoodNoFail432 r η U hU
    have hp:0<actualU01SharpRealVacuumIntegrand432 r η z U:=by
      simpa [actualU01SharpRealVacuumIntegrand432,he] using hU.1
    exact hp.ne'
  exact hpos.trans_le (measure_mono hsub)

theorem actualU01SharpComplexVacuumNonzero432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(hη:0<η)(hz:0≤z):
    actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r)
      (z:ℂ)≠0:=by
  rw [actualU01SharpRealVacuumIntegralCast432,Complex.ofReal_ne_zero]
  exact (actualU01SharpRealVacuumIntegralPositive432 r η z hη hz).ne'

end
end XuGap
#print axioms XuGap.actualU01SharpComplexVacuumNonzero432
#print axioms XuGap.actualU01SharpSourceIntegrable432
