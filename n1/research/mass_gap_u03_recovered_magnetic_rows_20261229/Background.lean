import Recovered.Primitive
import XuGap.ActualStationaryInverseRoster948
import XuGap.ActualStationaryGraphRoster948

/-! Vacant labels and constant input matrices in the actual countable packet type. -/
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

def vacant (I M : Type) (k : ℕ) : Family I M Empty k where
  coefficient := fun _ _ l => l.elim
  marks := fun _ _ l => l.elim
  degree := fun _ _ l => l.elim

theorem vacant_ok (u : M → ℂ) (k : ℕ) :
    (vacant I M k).absRead u ∧ (vacant I M k).read u = 0 := by
  constructor
  · intro i j
    exact (hasSum_fintype _).summable
  ext i j
  simp [Family.read,tsum_fintype]

def background (K : Matrix I I ℂ) (M : Type) : Packet I M :=
  ⟨Unit,Empty,Empty,constant K,vacant I M 1,vacant I M 2⟩

variable [Fintype I] [DecidableEq I]

theorem background_read (u : M → ℂ) (K : Matrix I I ℂ) :
    (background K M).ok u ∧ (background K M).read u = ⟨K,0,0⟩ := by
  have h₀ := constant_read K u
  have h₁ := vacant_ok (I:=I) u 1
  have h₂ := vacant_ok (I:=I) u 2
  exact ⟨⟨h₀.1,h₁.1,h₂.1⟩,jet_ext _ _ h₀.2 h₁.2 h₂.2⟩

def place (Y T : Packet I M) : Packet I M :=
  ⟨Empty,Y.L1,T.L2,vacant I M 0,Y.p1,T.p2⟩

theorem placed {u : M → ℂ} {Y T : Packet I M} (y : Y.ok u) (t : T.ok u) :
    (place Y T).ok u ∧
      (place Y T).read u = ⟨0,(Y.read u).c1,(T.read u).c2⟩ := by
  have h := vacant_ok (I:=I) u 0
  exact ⟨⟨h.1,y.2.1,t.2.2⟩,jet_ext _ _ h.2 rfl rfl⟩

#print axioms XuGap.MagneticGrid.Recovered.vacant
#print axioms XuGap.MagneticGrid.Recovered.vacant_ok
#print axioms XuGap.MagneticGrid.Recovered.background
#print axioms XuGap.MagneticGrid.Recovered.background_read
#print axioms XuGap.MagneticGrid.Recovered.place
#print axioms XuGap.MagneticGrid.Recovered.placed

end XuGap.MagneticGrid.Recovered
end
