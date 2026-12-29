import XuGap.ActualStationaryCompleteInverseBudget948

/-! Bind generated graph certificate to the same actual Gram and
zero-order inverse; compute the inverse coefficient bounds rather
than assume a Q1/Q2 provider. All exact original packet terms kept. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteGeneratedGraph948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJetRoster948 XuGap.ActualStationaryGraphRoster948
open XuGap.ActualStationaryInverseRoster948
open XuGap.ActualStationaryCompleteGraphBudget948 XuGap.ActualStationaryCompleteInverseBudget948
open XuGap.NativeStationaryInheritanceWeight947
variable {X M:Type} [Fintype X]
variable {d:X→X→ℝ} {ρ:X→M→ℝ} {a:ℝ}

def actualGenerated (U H Dd D G:Cert d ρ (27*a))
    (Z:Cert d ρ (81*(27*a))) (Q0:Matrix X X ℂ) (CQ:ℝ) (hCQ:0≤CQ)
    (hrow:∀ x,∑ y,rootedWeight (81*(27*a)) (d x y)*‖Q0 x y‖≤CQ)
    (hcol:∀ y,∑ x,rootedWeight (81*(27*a)) (d x y)*‖Q0 x y‖≤CQ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a) :
    Cert d ρ a :=
  graphBudget U H Dd (inverseBudget Z Q0 CQ hCQ hrow hcol hd hρ0 hρ ht (by positivity)) D G hd hρ0 hρ ht ha

theorem actualGenerated_exact (U H Dd D G:Cert d ρ (27*a))
    (Z:Cert d ρ (81*(27*a))) (Q0:Matrix X X ℂ) (CQ:ℝ) (hCQ:0≤CQ)
    (hrow:∀ x,∑ y,rootedWeight (81*(27*a)) (d x y)*‖Q0 x y‖≤CQ)
    (hcol:∀ y,∑ x,rootedWeight (81*(27*a)) (d x y)*‖Q0 x y‖≤CQ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a) :
    (actualGenerated U H Dd D G Z Q0 CQ hCQ hrow hcol hd hρ0 hρ ht ha).p =
    graphRoster U.p H.p Dd.p (inverseRoster Z.p Q0) D.p G.p := by
  unfold actualGenerated
  rw [graphBudget_exact,inverseBudget_exact]

end XuGap.ActualStationaryCompleteGeneratedGraph948
end

#print axioms XuGap.ActualStationaryCompleteGeneratedGraph948.actualGenerated_exact
