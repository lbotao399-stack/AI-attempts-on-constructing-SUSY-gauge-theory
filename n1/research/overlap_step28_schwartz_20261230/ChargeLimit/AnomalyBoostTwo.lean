import ChargeLimit.AnomalySpin
import ChargeLimit.AnomalyVelocity

/-! Differentiate the one-parameter subgroup along axis two. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered Frames
open Wedge

def boosted (t : ℝ) := spinPull (boost (-t))

lemma boost_flow : Flow boosted (boostField 2) where
  zero f := by
    ext u
    rw [boosted,spinPull_eq,boost_action]
    congr 1
    ext i
    fin_cases i <;> simp [realAction]
  cont f := (spinPull_cont f).comp (boost_continuous.comp continuous_neg)
  point f t u := by
    simp only [boosted,spinPull_eq,boostField_eq]
    exact ((f.smooth 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (boost_point u t)

lemma boost_two (W : IsWightman R) (f g : Test) :
    corr W (boostField 2 f) g + corr W f (boostField 2 g) = 0 := by
  have h := along boost_flow W 0 f g
  have he (s : ℝ) : corr W (boosted s f) (boosted s g) = corr W f g :=
    corr_spin W _ _ _
  simp only [boost_flow.zero,he] at h
  exact h.unique (hasDerivAt_const _ _)

end ChargeLimit.Anomaly
