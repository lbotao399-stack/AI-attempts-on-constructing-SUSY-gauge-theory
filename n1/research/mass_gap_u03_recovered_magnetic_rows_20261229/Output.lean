import Recovered.Inputs

/-! From the comparison data to the exact two-phase stationary matrix in the original physical basis. -/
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
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteBudgetRead948
variable {M L : Type}
open XuGap.ActualStationaryCompleteGeneratedRead948
variable {E : Chart n M}
open XuGap.ActualStationaryReflectedPair948
open XuGap.ActualStationaryJetReality948 XuGap.ActualNativeQuaternionicMatrix
variable {V : Data E A}

def Data.output (V : Data E A) :=
  produced V.H.coeff.p V.U.coeff.p V.Z.coeff.p V.D.coeff.p V.T.coeff.p V.G.inverse

def Data.raw (V : Data E A) := rawRead V.output (sample A E.mark)

def Data.formula (V : Data E A) :=
  rawOutput (V.H.read A) (V.U.read A) (inverseJet (V.Z.read A) V.G.inverse)
    (V.D.read A) (V.T.read A)

def Data.price (V : Data E A) :=
  generatedPrice V.H.cap V.U.cap V.Z.cap V.D.cap V.G.price V.T.cap

theorem evaluate (V : Data E A) :
    V.output.ok (sample A E.mark) ∧ (V.output.read (sample A E.mark)).c0=0 ∧
    V.raw = V.formula := by
  have g := gram_sources V.G
  exact literal_output (piece_ok V.H A) (piece_ok V.U A) (piece_ok V.Z A)
    (piece_ok V.D A) (moved_ok V.T A) g.1 g.2.1

theorem reality (h : V.realTerms) : jReal pairPhysical V.raw := by
  have g := gram_sources V.G
  rw [(evaluate V).2.2]
  exact primitive_real h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 g.1 g.2.1

theorem actual_edges (V : Data E A)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (g : 2*markPrice s ≤ n) :
    edges V.raw (V.price * measured s n) := by
  have p := gram_edges V.G
  rw [(evaluate V).2.2]
  exact generated_unprojected (measured_nonneg s n) (measure_ready g)
    p.1 V.T.coeff.h2 (piece_price V.H q) (piece_price V.U q)
    (piece_price V.Z q) (piece_price V.D q) p.2 (moved_price V.T q)

theorem physical_correction (V : Data E A)
    (h : mul (V.H.read A) (V.H.read A) = V.H.read A) :
    let Y := coarseOutput (V.H.read A) (V.U.read A)
      (inverseJet (V.Z.read A) V.G.inverse) (V.D.read A)
    Y.c0=0 → V.raw = Y.c1 + V.T.read A +
      (1-(V.H.read A).c0)*(Y.c2-V.T.read A)*(V.H.read A).c0 := by
  intro Y h₀
  exact (evaluate V).2.2.trans (corrected_raw _ h h₀)

#print axioms XuGap.MagneticGrid.Recovered.Data.output
#print axioms XuGap.MagneticGrid.Recovered.Data.raw
#print axioms XuGap.MagneticGrid.Recovered.Data.formula
#print axioms XuGap.MagneticGrid.Recovered.Data.price
#print axioms XuGap.MagneticGrid.Recovered.evaluate
#print axioms XuGap.MagneticGrid.Recovered.reality
#print axioms XuGap.MagneticGrid.Recovered.actual_edges
#print axioms XuGap.MagneticGrid.Recovered.physical_correction

end XuGap.MagneticGrid.Recovered
end
