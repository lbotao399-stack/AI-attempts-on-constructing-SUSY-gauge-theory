import ChargeLimit.EquationDensity
import Paper.Block

/-! Skewness of the differentiated pair form and the literal oriented force. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O : GaugeField (N*2) → Grassmann N}

def kernel (U : GaugeField (N*2)) : FieldOp N :=
  onSpin chargeConj * dirac r cut (fermionLinks U) e a

def force (U : GaugeField (N*2)) : Grassmann N :=
  (score r w e a U : ℂ) • 1 + form (kernel r cut e a U)

lemma kernel_cont :
    ContinuousOn (kernel r cut e a) {U | Regular (fermionLinks U)} :=
  continuousOn_const.mul ((dirac_cont r cut e a).comp links_continuous.continuousOn fun _ h => h)

lemma force_left (U : GaugeField (N*2)) :
    force false cut w e a U = linkForce cut w e.1 e.2 a U := by
  rw [force,kernel,dirac_left]
  rfl

lemma force_central (U : GaugeField (N*2)) (y : Grassmann N) :
    force r cut w e a U * y = y * force r cut w e a U := by
  rw [force,add_mul,mul_add,form_commute,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

variable {w} {U : GaugeField (N*2)}

lemma kernel_deriv (h : w.density U ≠ 0) :
    HasDerivAt (fun t => pairForm cut (flow r e a t U)) (kernel r cut e a U) 0 := by
  simp only [pairForm,flow,transport]
  exact (dirac_deriv r cut (fermionLinks U) e a (admitted r e a h)).const_mul _

lemma kernel_entry (h : w.density U ≠ 0) (p q : Component N) :
    HasDerivAt (fun t => pairForm cut (flow r e a t U) p q) (kernel r cut e a U p q) 0 :=
  (Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (kernel_deriv r cut e a h)

theorem kernel_skew (h : w.density U ≠ 0) :
    (kernel r cut e a U)ᵀ = -kernel r cut e a U := by
  ext p q
  refine (kernel_entry r cut e a h q p).unique
    ((kernel_entry r cut e a h p q).neg.congr_of_eventuallyEq ?_)
  filter_upwards [admitted r e a h] with t ht
  rw [← transport] at ht
  exact congrArg (fun M : FieldOp N => M p q) (charge_overlap cut _ ht)

end ChargeLimit.Equation
