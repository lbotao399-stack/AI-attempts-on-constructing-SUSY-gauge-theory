import XuGap.ActualD01PositiveBorelMask
namespace XuGap.ActualD01FixedBorelMask
noncomputable section
open scoped Matrix ComplexOrder Matrix.L2OpNorm Topology BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01CollarEnergyExtension ActualD01JointBorelMask ActualD01PositiveBorelMask
variable {n:ℕ} [NeZero n]
def thresholdPair (t:PositiveThreshold):Config n→Config n×PositiveThreshold:=fun U=>(U,t)
omit [NeZero n] in
theorem threshold_pair_measurable (t:PositiveThreshold):Measurable (thresholdPair (n:=n) t):=
  measurable_id.prodMk measurable_const
def jointHigh (x:Config n×PositiveThreshold):Op n:=extensionMask x.1 (fun lam=>decide (x.2.val<lam))
def jointLow (x:Config n×PositiveThreshold):Op n:=extensionMask x.1 (fun lam=>decide (0<lam∧lam≤x.2.val))
theorem joint_high_measurable:Measurable (jointHigh (n:=n)):=strict_high_joint_borel
theorem joint_low_measurable:Measurable (jointLow (n:=n)):=positive_low_joint_borel
def fixedHigh (t:PositiveThreshold):Config n→Op n:=jointHigh∘thresholdPair t
def fixedLow (t:PositiveThreshold):Config n→Op n:=jointLow∘thresholdPair t
theorem fixed_high_measurable (t:PositiveThreshold):Measurable (fixedHigh (n:=n) t):=
  joint_high_measurable.comp (threshold_pair_measurable t)
theorem fixed_low_measurable (t:PositiveThreshold):Measurable (fixedLow (n:=n) t):=
  joint_low_measurable.comp (threshold_pair_measurable t)
theorem fixed_high_eq (t:PositiveThreshold) (U:Config n):fixedHigh t U=extensionMask U (fun lam=>decide (t.val<lam)):=rfl
theorem fixed_low_eq (t:PositiveThreshold) (U:Config n):fixedLow t U=extensionMask U (fun lam=>decide (0<lam∧lam≤t.val)):=rfl
#print axioms threshold_pair_measurable
#print axioms joint_high_measurable
#print axioms joint_low_measurable
#print axioms fixed_high_measurable
#print axioms fixed_low_measurable
#print axioms fixed_high_eq
#print axioms fixed_low_eq
end
end XuGap.ActualD01FixedBorelMask
