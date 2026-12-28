import D4Bridge.TwoScaleFlux

/-! Keep the dotted preimages in the symmetric stress. The anomalous scalar contributes to both the mixed block and its metric trace. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] (R : RotationFields V)
def partnerMixed (i k : Fin 2) : V :=
  -(1/2:ℂ) • (R.Q k (R.j i) + R.Q i (R.j k)) +
    (3/2:ℂ) • spinEpsilon i k • R.q' R.Xstar

def partnerLower (i k : Fin 2) : V :=
  -(1/2:ℂ) • (R.Q k (R.l i) + R.Q i (R.l k))

theorem traced_odd (i k : Fin 2) :
    R.Q i (R.Q k R.X) = spinEpsilon i k • (-R.v₀ + R.q (R.q' R.Xstar)) := by
  fin_cases i <;> fin_cases k
  · simp [R.Q_square,spinEpsilon]
  · simpa [spinEpsilon] using R.anomaly_twice
  · change R.Q 1 (R.Q 0 R.X) = spinEpsilon 1 0 • _
    rw [eq_neg_of_add_eq_zero_left (R.QQ 1 0 R.X), R.anomaly_twice]
    simp [spinEpsilon,add_comm]
  · simp [R.Q_square,spinEpsilon]

theorem explicit_odd (i : Fin 2) (v : V) :
    R.Q i (R.q v) = (2:ℂ) • R.d i v - R.q (R.Q i v) :=
  eq_sub_of_add_eq' (R.qQ i v)

theorem mixed_with_partner (i k : Fin 2) :
    R.mixed i k = R.L i k + (1/4:ℂ) • spinEpsilon i k • R.v₀ +
      R.q (partnerMixed R i k - (2:ℂ) • spinEpsilon i k • R.q' R.Xstar) := by
  have e : R.q' (R.l k) = R.q (R.j k) - R.Q k R.X := by
    rw [← R.anomaly k]
    abel
  simp only [RotationFields.mixed,RotationFields.L,partnerMixed,e,map_sub,
    explicit_odd,traced_odd,map_add,map_smul]
  fin_cases i <;> fin_cases k <;> simp [spinEpsilon,RotationFields.v₀] <;> module

theorem metric_with_partner :
    R.metricTrace = R.v₀ - (2:ℂ) • R.q (R.q' R.Xstar) := by
  rw [RotationFields.metricTrace,mixed_with_partner,mixed_with_partner,R.L_swap 0 1]
  simp [partnerMixed,spinEpsilon]
  module

theorem pm_with_partner (i k : Fin 2) :
    R.Tpm i k = R.L i k - (3/4:ℂ) • spinEpsilon i k • R.v₀ + R.q (partnerMixed R i k) := by
  rw [RotationFields.Tpm,mixed_with_partner,metric_with_partner,map_sub,map_smul,map_smul]
  module

theorem mm_with_partner (i k : Fin 2) :
    R.Tmm i k = (1/2:ℂ) • (R.d i (R.l k) + R.d k (R.l i)) + R.q (partnerLower R i k) := by
  simp only [RotationFields.Tmm, explicit_odd,partnerLower,map_smul,map_add]
  module

#print axioms XuGap.NativeSchwartz.partnerMixed
#print axioms XuGap.NativeSchwartz.partnerLower
#print axioms XuGap.NativeSchwartz.traced_odd
#print axioms XuGap.NativeSchwartz.explicit_odd
#print axioms XuGap.NativeSchwartz.mixed_with_partner
#print axioms XuGap.NativeSchwartz.metric_with_partner
#print axioms XuGap.NativeSchwartz.pm_with_partner
#print axioms XuGap.NativeSchwartz.mm_with_partner
end XuGap.NativeSchwartz
