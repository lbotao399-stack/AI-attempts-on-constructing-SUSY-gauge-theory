import ActualOldAmbientProductBorel432

/-! Ordinary continuous composition in the literal finite
ambient space, with explicit product Borel structure. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {K X:Type*}[MeasurableSpace K][TopologicalSpace X][MeasurableSpace X][BorelSpace X]
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]
local notation "F" => ActualOldFrameAmbient432 n
local notation "A" => ActualFrameInput n
local notation "Z" => FrameVec I
theorem actualOldAmbientContinuousComposeBorel432
    (g:F×(A×Z)→X)(hg:Continuous g)
    (f:K→F)(a:K→A)(z:K→Z)(hf:Measurable f)(ha:Measurable a)(hz:Measurable z):
    Measurable (fun k=>g (f k,(a k,z k))) := by
  letI : BorelSpace (F×(A×Z)) := actualOldAmbientProductBorel432 (n:=n) (I:=I)
  exact hg.measurable.comp (hf.prodMk (ha.prodMk hz))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientContinuousComposeBorel432
