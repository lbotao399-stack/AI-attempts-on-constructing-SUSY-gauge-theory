import Recovered.Delay

/-! Three successive plateaux with literal incoming prices, recorded only through the final step. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryVariableRoster948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryPlateauRecovery948
variable {B R : ℝ} {i d N : ℕ}
variable {k : ℕ}

structure Caps where
  first : ℝ
  second : ℝ
  scalar : ℝ
  h1 : 0 < first
  h2 : 0 < second
  hs : 0 < scalar

structure Track (k : ℕ) where
  a : ℕ → ℝ
  term : ∀ t, RootedRoster k (a t)

def Track.mass (P : Track k) (t : ℕ) := (P.term t).mass

structure Tower (N : ℕ) (b : Caps) where
  f : Track 1
  g : Track 2
  s : Track 2
  i : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  length : i+u+v+w ≤ N
  pay1 : paid (f.mass i) b.first u
  pay2 : paid (g.mass (i+u)) b.second v
  pay3 : paid (s.mass (i+u+v)) b.scalar w
  step1 : ∀ t, i ≤ t → t < N →
    VariableUpdate (f.term t) (f.term (t+1)) (b.first/4) (1/4)
  step2 : ∀ t, i+u ≤ t → t < N → f.mass t ≤ b.first → f.mass (t+1) ≤ b.first →
    VariableUpdate (g.term t) (g.term (t+1)) (b.second/4) (1/4)
  step3 : ∀ t, i+u+v ≤ t → t < N → f.mass t ≤ b.first → f.mass (t+1) ≤ b.first →
    g.mass t ≤ b.second → g.mass (t+1) ≤ b.second →
    VariableUpdate (s.term t) (s.term (t+1)) (b.scalar/4) (1/4)

#print axioms XuGap.MagneticGrid.Recovered.Caps
#print axioms XuGap.MagneticGrid.Recovered.Track
#print axioms XuGap.MagneticGrid.Recovered.Track.mass
#print axioms XuGap.MagneticGrid.Recovered.Tower

end XuGap.MagneticGrid.Recovered
end
