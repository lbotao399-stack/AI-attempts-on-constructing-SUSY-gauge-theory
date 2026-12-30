import Recovered.Background

/-! Generate the first degree with an empty lower graph, then subtract its transport before recovering the second. -/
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

def produce (H U Z D G : Packet I M) (L : Mat) : Packet I M :=
  graphRoster (background 1 M) H U (inverseRoster Z L) D G

def initial (H U Z D : Packet I M) (L : Mat) :=
  produce H U Z D (background 0 M) L

def lower (H U Z D T : Packet I M) (L : Mat) :=
  place (initial H U Z D L) T

def corrected (H U Z D T : Packet I M) (L : Mat) :=
  produce H U Z D (lower H U Z D T L) L

def produced (H U Z D T : Packet I M) (L : Mat) : Packet I M :=
  packetAdd (lower H U Z D T L) (place (background 0 M) (corrected H U Z D T L))

theorem produce_read {G : Packet I M} (h : H.ok u) (e : U.ok u) (v : Z.ok u)
    (d : D.ok u) (g : G.ok u)
    (r : (Z.read u).c0 * L = 1) (l : L * (Z.read u).c0 = 1) :
    (produce H U Z D G L).ok u ∧
    (produce H U Z D G L).read u =
      unmatched (H.read u) (U.read u) (inverseJet (Z.read u) L) (D.read u) (G.read u) := by
  obtain ⟨h₀,x⟩ := background_read u (1 : Mat)
  have q := inverse_roster_read Z L u v _ (inverse_right r) rfl l
  have p := graph_roster_read _ _ _ _ _ _ _ h₀ h e q.1 d g x
  rw [q.2] at p
  exact p

theorem lower_read (h : H.ok u) (e : U.ok u) (v : Z.ok u)
    (d : D.ok u) (t : T.ok u)
    (r : (Z.read u).c0 * L = 1) (l : L * (Z.read u).c0 = 1) :
    (lower H U Z D T L).ok u ∧
    (lower H U Z D T L).read u =
      degreeOne (H.read u) (U.read u) (inverseJet (Z.read u) L) (D.read u) (T.read u).c2 := by
  obtain ⟨h₀,x⟩ := background_read u (0 : Mat)
  have k := produce_read h e v d h₀ r l
  have w := placed k.1 t
  rw [k.2,x] at w
  exact w

theorem corrected_read (h : H.ok u) (e : U.ok u) (v : Z.ok u)
    (d : D.ok u) (t : T.ok u)
    (r : (Z.read u).c0 * L = 1) (l : L * (Z.read u).c0 = 1) :
    (corrected H U Z D T L).ok u ∧
    ((corrected H U Z D T L).read u).c2 =
      second (H.read u) (U.read u) (inverseJet (Z.read u) L) (D.read u) (T.read u).c2 := by
  obtain ⟨a,b⟩ := lower_read h e v d t r l
  have p := produce_read h e v d a r l
  rw [b] at p
  exact ⟨p.1,congrArg Jet.c2 p.2⟩

#print axioms XuGap.MagneticGrid.Recovered.produce
#print axioms XuGap.MagneticGrid.Recovered.initial
#print axioms XuGap.MagneticGrid.Recovered.lower
#print axioms XuGap.MagneticGrid.Recovered.corrected
#print axioms XuGap.MagneticGrid.Recovered.produced
#print axioms XuGap.MagneticGrid.Recovered.produce_read
#print axioms XuGap.MagneticGrid.Recovered.lower_read
#print axioms XuGap.MagneticGrid.Recovered.corrected_read

end XuGap.MagneticGrid.Recovered
end
