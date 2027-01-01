import ActualPaperNativeFrozenPacket432
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac Complex
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 600000
variable {n:Side}
/-- Entire coupling continuation of the same actual scalar packet, with
fixed inventory, cutoff and real native charge. No complexified field. -/
def actualPaperNativeFrozenComplexPacket432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n)(U:Config SU.group n):ℂ:=
  if Spark (pad b) I∧I⊆flags b.threshold U then
    Complex.exp (-z*(actualPaperFrozenCharge432 c b I U:ℂ))*(actualPaperNativeCutoffComponent432 r I U:ℂ) else 0
/-- Pointwise norm of the actual complex coupling is exactly the old real
packet at Re z, permitting the identical old large-field price. -/
theorem actualPaperNativeFrozenComplexNorm432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n)(U:Config SU.group n):
    ‖actualPaperNativeFrozenComplexPacket432 c b z r I U‖=actualPaperNativeFrozenPacket432 c b z.re r I U:=by
  unfold actualPaperNativeFrozenComplexPacket432 actualPaperNativeFrozenPacket432
  split_ifs
  · rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg (actualPaperNativeCutoffComponentRange432 r I U).1]
    congr 2
    simp [Complex.mul_re]
  · simp
theorem actualPaperNativeFrozenComplexReal432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)(U:Config SU.group n):
    actualPaperNativeFrozenComplexPacket432 c b (β:ℂ) r I U=(actualPaperNativeFrozenPacket432 c b β r I U:ℂ):=by
  unfold actualPaperNativeFrozenComplexPacket432 actualPaperNativeFrozenPacket432
  split_ifs
  · simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  · simp
theorem actualPaperNativeFrozenComplexLocal432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n)(h:Decent c b):
    LocalOn (region b I) (actualPaperNativeFrozenComplexPacket432 c b z r I):=by
  intro U V hUV
  have hP:=actualPaperFrozenProtectLocal432 (G:=SU.group) b h.radius I U V hUV
  have hP':I⊆flags b.threshold U↔I⊆flags b.threshold V:=decide_eq_decide.mp hP
  have hcut:=actualPaperNativeCutoffComponentLocal432 r I U V (agrees_mono hUV (subset_region b I))
  unfold actualPaperNativeFrozenComplexPacket432
  rw [actualPaperFrozenChargeLocal432 c b I h U V hUV,hcut]
  simp only [hP']
theorem actualPaperNativeFrozenComplexGauge432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n):
    GaugeInvariant (actualPaperNativeFrozenComplexPacket432 c b z r I):=by
  intro k U
  simp only [actualPaperNativeFrozenComplexPacket432,gauge_flags,actualPaperFrozenChargeGauge432 c b I k U,
    actualPaperNativeCutoffComponentGauge432 r I k U]
theorem actualPaperNativeFrozenComplexMeas432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n):
    Measurable (actualPaperNativeFrozenComplexPacket432 c b z r I):=by
  unfold actualPaperNativeFrozenComplexPacket432
  by_cases hS:Spark (pad b) I
  · simp only [hS,true_and]
    have he:{U:Config SU.group n|I⊆flags b.threshold U}=
        ⋂x:{x:Site n//x∈I},{U:Config SU.group n|x.val∈flags b.threshold U}:=by ext U;simp;rfl
    refine Measurable.ite (he.symm ▸ MeasurableSet.iInter (fun x=>(flags_open x.val b.threshold).measurableSet)) ?_ measurable_const
    exact (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (actualPaperFrozenChargeMeas432 c b I)))).mul
      (Complex.continuous_ofReal.measurable.comp (actualPaperNativeCutoffComponentMeas432 r I))
  · simp [hS,measurable_const]
theorem actualPaperNativeFrozenComplexHolo432(c:Clip)(b:BudgetPoint)(r:ℝ)(I:Support n)(U:Config SU.group n):
    Differentiable ℂ (fun z=>actualPaperNativeFrozenComplexPacket432 c b z r I U):=by
  unfold actualPaperNativeFrozenComplexPacket432
  by_cases h:Spark (pad b) I∧I⊆flags b.threshold U
  · simp only [if_pos h]
    fun_prop
  · simp [h]
theorem actualPaperNativeFrozenComplexConj432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n)(U:Config SU.group n):
    starRingEnd ℂ (actualPaperNativeFrozenComplexPacket432 c b (starRingEnd ℂ z) r I U)=
      actualPaperNativeFrozenComplexPacket432 c b z r I U:=by
  unfold actualPaperNativeFrozenComplexPacket432
  split_ifs
  · simp [←Complex.exp_conj]
  · simp
end
end Paper
#print axioms Paper.actualPaperNativeFrozenComplexNorm432
#print axioms Paper.actualPaperNativeFrozenComplexReal432
#print axioms Paper.actualPaperNativeFrozenComplexLocal432
#print axioms Paper.actualPaperNativeFrozenComplexGauge432
#print axioms Paper.actualPaperNativeFrozenComplexMeas432
#print axioms Paper.actualPaperNativeFrozenComplexHolo432
#print axioms Paper.actualPaperNativeFrozenComplexConj432
