import XuGap.ActualStationaryVariableRoster948
import XuGap.ActualStationaryCompletePacketRate948

/-! Terminal two-degree rates chosen independently by original
schedule. Common minimum rate is achieved on the SAME rooted
coefficient arrays, with no extra physical coefficient or mass. -/
noncomputable section
namespace XuGap.ActualStationaryVariableRate948
open scoped Matrix BigOperators
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteCanonicalMass948
open XuGap.ActualStationaryCompletePacketRate948
variable {k:ℕ} {a b:ℝ}

def rateRestrict (r:RootedRoster k b) (hab:a≤b):RootedRoster k a where
  X:=r.X
  M:=r.M
  L:=r.L
  finite:=r.finite
  nonempty:=r.nonempty
  F:=r.F
  d:=r.d
  d_nonneg:=r.d_nonneg
  ρ:=r.ρ
  ρ_nonneg:=r.ρ_nonneg
  hsum:=by
    letI:=r.finite
    letI:=r.nonempty
    exact (budget_rate r.F r.d r.ρ r.d_nonneg r.ρ_nonneg a b r.mass hab
      (actual_mass_budget r.F r.d r.ρ b r.hsum)).1

theorem restricted_mass (r:RootedRoster k b) (hab:a≤b):
    (rateRestrict r hab).mass≤r.mass := by
  letI:=r.finite
  letI:=r.nonempty
  exact mass_le_of_budget r.F r.d r.ρ a r.mass (budget_rate r.F r.d r.ρ r.d_nonneg r.ρ_nonneg a b r.mass hab
      (actual_mass_budget r.F r.d r.ρ b r.hsum))

theorem combined_minimum_rate {a1 a2:ℝ} (r1:RootedRoster 1 a1) (r2:RootedRoster 2 a2):
    (rateRestrict r1 (min_le_left a1 a2)).mass+
      (rateRestrict r2 (min_le_right a1 a2)).mass≤r1.mass+r2.mass :=
  add_le_add (restricted_mass r1 _) (restricted_mass r2 _)

end XuGap.ActualStationaryVariableRate948
end
#print axioms XuGap.ActualStationaryVariableRate948.restricted_mass
#print axioms XuGap.ActualStationaryVariableRate948.combined_minimum_rate
