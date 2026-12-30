import Recovered.Couple
import Recovered.Sight

/-! The Band has exactly the terminal spectral projection, graph and exponential weight. -/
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

def recorded (p : PatchChoice) (W c : ℝ) (A : Config n) (k : ℕ) (K : Op n) : Prop :=
  ∃ d : Band A (totalPrice p.D W), d.H = positive k A ∧ d.C₀ = graphC (positive k A) K ∧
    d.width = k ∧ d.F = physicalGraph k A K ∧ d.w = pullWeight (stationaryWeight n c)

theorem record (w : p.late W C n)
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (u : Stationary (pushMatrix K) W) (k : ℕ) : recorded p W u.c A k K := by
  obtain ⟨x,y,t⟩ := terminal_equal (K:=K) k p.p.le (p.loops n A q) w.2.1
  exact ⟨sampledBand k p.p.le (p.loops n A q) w.2.1 u,x,y,rfl,
    (terminal_graph k p.p.le (p.loops n A q) w.2.1 u).symm.trans t,rfl⟩

def delivered (p : PatchChoice) (z : Sight p) (h g : C(UnitBox,ℝ)) (ε : ℝ)
    (c : ℝ) (A : Config n) (k : ℕ) (Z : Couple H n) : Prop :=
  absolute Z A ∧ H.f.mass N ≤ π₀.first ∧ H.g.mass N ≤ π₀.second ∧
    H.s.mass N ≤ π₀.scalar ∧
    recorded p (historyPrice p.s π₀) c A k (Z.read A) ∧
    identifies p (historyPrice p.s π₀) z.left z.right h g ε A k (Z.read A)

theorem limit_tower (z : Sight p) (d : Caps) (h g : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
      ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ k N : ℕ, ∀ {H : Tower N d},
      ∀ Z : Couple H n, ∀ c, Carries Z c → jReal pairPhysical (Z.read A) →
        delivered p z h g ε c A k Z := by
  obtain ⟨L,t⟩ := uniform_registration (p:=p) z.lines (historyPrice p.s d) 0 h g e
  refine ⟨L,?_⟩
  intro i l j n _ side A q k N H Z c v r
  obtain ⟨w,b⟩ := t i l j n side
  let u := towerStationary r v q
  exact ⟨(weighted_reading v q).1,(recovered H).1,(recovered H).2.1,
    (recovered H).2.2,record w q u k,b A q k _ u⟩

#print axioms XuGap.MagneticGrid.Recovered.recorded
#print axioms XuGap.MagneticGrid.Recovered.record
#print axioms XuGap.MagneticGrid.Recovered.delivered
#print axioms XuGap.MagneticGrid.Recovered.limit_tower

end XuGap.MagneticGrid.Recovered
end
