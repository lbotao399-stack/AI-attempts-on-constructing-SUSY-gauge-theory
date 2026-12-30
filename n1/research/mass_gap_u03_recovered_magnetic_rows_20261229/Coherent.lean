import Recovered.Support
import Recovered.Grouped

/-! Identify the computed output and the transported rows coefficient by coefficient, before the final projection. -/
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
open XuGap.ActualStationaryGeneratedJets948

def agrees (Z : Couple H n) (V : Data E A) : Prop :=
  matchesAt Z.one.family Z.one.mark V.output.p1 E.mark ∧
    matchesAt Z.two.family Z.two.mark V.output.p2 E.mark

theorem actual_terms (v : agrees Z V) (h : absolute Z A) :
    Z.one.read A = V.output.p1.read (sample A E.mark) ∧
    Z.two.read A = V.output.p2.read (sample A E.mark) :=
  ⟨same_read v.1 h.1 (evaluate V).1.2.1,same_read v.2 h.2 (evaluate V).1.2.2⟩

theorem actual_raw (v : agrees Z V) (h : absolute Z A) :
    Z.read A = V.raw := by
  obtain ⟨u,w⟩ := actual_terms v h
  exact congrArg₂ (·+·) u w

theorem actual_formula (v : agrees Z V) (h : absolute Z A) :
    Z.read A = V.formula :=
  (actual_raw v h).trans (evaluate V).2.2

theorem actual_real (v : agrees Z V) (h : absolute Z A) (e : V.pairedTerms) :
    jReal pairPhysical (Z.read A) := by
  rw [actual_raw v h]
  exact reality (data_real e)

theorem actual_second (v : agrees Z V) (h : absolute Z A)
    (e : mul (V.H.read A) (V.H.read A) = V.H.read A) :
    let Y := coarseOutput (V.H.read A) (V.U.read A)
      (inverseJet (V.Z.read A) V.G.inverse) (V.D.read A)
    Y.c0=0 → Z.read A = Y.c1 + V.T.read A +
      (1-(V.H.read A).c0)*(Y.c2-V.T.read A)*(V.H.read A).c0 := by
  intro Y t
  exact (actual_raw v h).trans (physical_correction V e t)

#print axioms XuGap.MagneticGrid.Recovered.agrees
#print axioms XuGap.MagneticGrid.Recovered.actual_terms
#print axioms XuGap.MagneticGrid.Recovered.actual_raw
#print axioms XuGap.MagneticGrid.Recovered.actual_formula
#print axioms XuGap.MagneticGrid.Recovered.actual_real
#print axioms XuGap.MagneticGrid.Recovered.actual_second

end XuGap.MagneticGrid.Recovered
end
