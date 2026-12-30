import Recovered.SameHistory
import HeldLower

/-! Embed both weighted estimates into the existing magnetic and flat numerical scale choices. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {P : BlockMap T n}

open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativeTorusWeight (torusWeight torusWeight_ge torusNatDist torusShift
  torusNatDist_le indexNatLength)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
variable {c : ℝ}
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualNativeQuaternionicMatrix
variable {K J : Op n} {N : ℕ} {π₀ : Caps} {H : Tower N π₀}
variable {W C : ℝ} {p : PatchChoice}
variable {Z : Couple H n} {ε : ℝ}
open XuGap.ActualMagneticGraphProjector
variable {u : ℝ}
variable {R : Scalar (H.s.term N) n} {M : Type} {E : Chart n M} {V : Data E A}
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)

def budgetPrice (d : Caps) : ℝ := (d.first+d.second)*fibrePrice

theorem budget_pos (d : Caps) : 0 < budgetPrice d :=
  mul_pos (add_pos d.h1 d.h2) fibre_pos

theorem magnetic_price (s : Selection) (d : Caps) :
    historyPrice s d ≤ connectedPrice s (budgetPrice d) 1 := by
  unfold connectedPrice rowPrice
  apply mul_le_mul_of_nonneg_left _ (budget_pos _).le
  have p := chart_positive s
  unfold markPrice
  refine max_le ?_ ?_ <;> norm_num
  linarith only [p]

theorem flat_price (d : Caps) :
    budgetPrice d * 4 ≤ vacuumPrice (budgetPrice d) 1 := by
  unfold vacuumPrice rowPrice
  exact mul_le_mul_of_nonneg_left (by norm_num) (budget_pos _).le

theorem flat_unit (h : 8 ≤ n) : 4*(n:ℝ)⁻¹^2 ≤ 1 := by
  have v : (8:ℝ) ≤ n := by exact_mod_cast h
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith only [v]

theorem flat_cost (d : Caps) (h : 8 ≤ n) :
    sharpCost d (4*(n:ℝ)⁻¹^2) ≤ vacuumPrice (budgetPrice d) 1 * (n:ℝ)⁻¹^2 := by
  have f : (4*(n:ℝ)⁻¹^2)^2 ≤ 4*(n:ℝ)⁻¹^2 := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (flat_unit h)
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f fibre_pos.le) d.h2.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (flat_price d) (sq_nonneg _))
  unfold sharpCost budgetPrice
  linarith only [v]

def enlarge (z : Stationary (pushMatrix K) W) (g : W ≤ C) : Stationary (pushMatrix K) C :=
  let t := mul_le_mul_of_nonneg_right g (sq_nonneg (n:ℝ)⁻¹)
  ⟨z.c,z.hc,z.hr,z.size.trans g,z.real,fun i => (z.rows i).trans t,fun j => (z.cols j).trans t⟩

#print axioms XuGap.MagneticGrid.Recovered.budgetPrice
#print axioms XuGap.MagneticGrid.Recovered.budget_pos
#print axioms XuGap.MagneticGrid.Recovered.magnetic_price
#print axioms XuGap.MagneticGrid.Recovered.flat_price
#print axioms XuGap.MagneticGrid.Recovered.flat_unit
#print axioms XuGap.MagneticGrid.Recovered.flat_cost
#print axioms XuGap.MagneticGrid.Recovered.enlarge

end XuGap.MagneticGrid.Recovered
end
