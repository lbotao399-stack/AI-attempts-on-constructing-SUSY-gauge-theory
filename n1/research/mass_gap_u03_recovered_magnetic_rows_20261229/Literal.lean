import Recovered.Generated

/-! The two marked degrees of the computed packet give the prescribed physical matrix. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryGeneratedJetRoster948 XuGap.ActualStationaryGraphRoster948
open XuGap.ActualStationaryInverseRoster948 XuGap.ActualStationaryTwoPhaseReality948
variable {I M : Type}
variable [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
variable {H U Z D T : Packet I M} {L : Matrix I I ℂ} {u : M → ℂ}

def rawRead (P : Packet I M) (u : M → ℂ) := P.p1.read u + P.p2.read u

theorem literal_output (h : H.ok u) (e : U.ok u) (v : Z.ok u)
    (d : D.ok u) (t : T.ok u)
    (r : (Z.read u).c0 * L = 1) (l : L * (Z.read u).c0 = 1) :
    let P := produced H U Z D T L
    P.ok u ∧ (P.read u).c0 = 0 ∧
    rawRead P u = rawOutput (H.read u) (U.read u) (inverseJet (Z.read u) L)
      (D.read u) (T.read u).c2 := by
  obtain ⟨a,b⟩ := lower_read h e v d t r l
  obtain ⟨c,f⟩ := corrected_read h e v d t r l
  obtain ⟨o,p⟩ := background_read u (0 : Mat)
  obtain ⟨j,k⟩ := placed o c
  have g := packet_add_read _ _ _ a j
  rw [b,k,f,p] at g
  refine ⟨g.1,?_,?_⟩
  · have i := congrArg Jet.c0 g.2
    simp only [degreeOne,add,add_zero] at i
    exact i
  have i := congrArg (fun B : Jet (R := Mat) => B.c1+B.c2) g.2
  simp only [degreeOne,add,add_zero] at i
  exact i.trans (add_assoc _ _ _).symm

#print axioms XuGap.MagneticGrid.Recovered.rawRead
#print axioms XuGap.MagneticGrid.Recovered.literal_output

end XuGap.MagneticGrid.Recovered
end
