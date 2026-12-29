import XuGap.ActualStationaryCompleteGeneratedGraph948

/-! The actual compressed Gram packet itself is the original
R P R† triple; exact complete-path budget from actual primitive
row/projection/adjoint packets on the common padded slot chart. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteGramBudget948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJetRoster948 XuGap.ActualStationaryGraphRoster948
open XuGap.ActualStationaryCompleteGraphBudget948 XuGap.ActualStationaryCompleteGeneratedGraph948
open XuGap.ActualStationaryInverseRoster948
open XuGap.NativeStationaryInheritanceWeight947
variable {X M:Type} [Fintype X]
variable {d:X→X→ℝ} {ρ:X→M→ℝ} {a:ℝ}

def gramBudget (R P Rd:Cert d ρ (9*a))
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a) :
    Cert d ρ a := by
  let R9:Cert d ρ (3*(3*a)):=R.weaken hd hρ0 (by linarith)
  let P3:Cert d ρ (3*a):=P.weaken hd hρ0 (by linarith)
  let Rd1:Cert d ρ a:=Rd.weaken hd hρ0 (by linarith)
  exact (R9.mul P3 hd hρ0 hρ ht (by positivity)).mul Rd1 hd hρ0 hρ ht ha

theorem gramBudget_exact (R P Rd:Cert d ρ (9*a))
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a) :
    (gramBudget R P Rd hd hρ0 hρ ht ha).p=packetTriple R.p P.p Rd.p := by rfl

end XuGap.ActualStationaryCompleteGramBudget948
end

#print axioms XuGap.ActualStationaryCompleteGramBudget948.gramBudget_exact
