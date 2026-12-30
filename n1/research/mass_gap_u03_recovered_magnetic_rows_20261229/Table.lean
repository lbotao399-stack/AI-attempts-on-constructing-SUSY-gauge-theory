import Recovered.Prices

/-! One tower and one family of physical loop readings on both patches. -/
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

structure Table (d : Caps) (n : ℕ) [NeZero n] (a : ℝ) where
  depth : ℕ
  tower : Tower depth d
  rows : Couple tower n
  action : Scalar (tower.s.term depth) n
  support : Support rows a
  reality : ∀ U, absolute rows U → jReal pairPhysical (rows.read U)
  conjugate : action.paired

def from_labels (d : Support Z a) (t : Z.labels) (v : R.paired) : Table π₀ n a :=
  ⟨N,H,Z,R,d,fun _ _ => real_reading t,v⟩

def from_data (d : Support Z a)
    (v : R.paired) (h : ∀ A, absolute Z A → ∃ M : Type, ∃ E : Chart n M,
      ∃ U : Data E A, agrees Z U ∧ U.pairedTerms) : Table π₀ n a :=
  ⟨N,H,Z,R,d,fun A t => by
    obtain ⟨M,E,U,e,b⟩ := h A t
    exact actual_real e t b,v⟩

def magnetic (z : Table π₀ n a) (e : doubleWindow n a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    Stationary (pushMatrix (z.rows.read A)) (connectedPrice s (budgetPrice π₀) 1) :=
  let w := support_carries z.support (single_of_double e)
  enlarge (towerStationary (z.reality A (weighted_reading w q).1) w q) (magnetic_price s π₀)

def vacuum (z : Table π₀ n a) (e : doubleWindow n a) (h : 8 ≤ n)
    (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    Stationary (pushMatrix (z.rows.read A)) (vacuumPrice (budgetPrice π₀) 1) :=
  let b := (positive_flat z.support z.conjugate e q).1
  combine (z.reality A b.1) (rowPrice_nonneg (budget_pos π₀).le (by norm_num))
    (positive_exponent z.support.pos).le (min_le_right _ _)
    (weighted_raise b.2.1 (flat_cost π₀ h))

theorem unaltered (z : Table π₀ n a) (e : doubleWindow n a) (h : 8 ≤ n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (U : Config n) (g : U ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    (magnetic z e q).c = exponent a ∧ (vacuum z e h g).c = exponent a ∧
    0 < exponent a := ⟨rfl,rfl,positive_exponent z.support.pos⟩

#print axioms XuGap.MagneticGrid.Recovered.Table
#print axioms XuGap.MagneticGrid.Recovered.from_labels
#print axioms XuGap.MagneticGrid.Recovered.from_data
#print axioms XuGap.MagneticGrid.Recovered.magnetic
#print axioms XuGap.MagneticGrid.Recovered.vacuum
#print axioms XuGap.MagneticGrid.Recovered.unaltered

end XuGap.MagneticGrid.Recovered
end
