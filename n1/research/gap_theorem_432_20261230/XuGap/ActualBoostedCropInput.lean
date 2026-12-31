import XuGap.ActualTransferBoostGeometry
import XuGap.ActualTransverseCrop

noncomputable section

open Real

open scoped InnerProductSpace

namespace XuGap

theorem actualTransverseCrop_one (E:ℝ) (hE:0≤E) (a b c d:ℝ) (p:FourMomentum)
    (hf:‖p.2‖≤p.1) (h1:p.1≤E) (ha:a≤p.2 0) (hb:p.2 0≤b) (hc:c≤p.2 1) (hd:p.2 1≤d):
    actualTransverseCropSymbol E hE a b c d p=1:=by
  have hc1:(actualCutCoord E hE 1 p:ℝ)=p.2 0:=by
    simp only [actualCutCoord,momentumSymbol,if_pos (show ‖p.2‖≤p.1∧p.1≤E from ⟨hf,h1⟩),Complex.ofReal_re]
    change component (Fin.succ (0:Fin 3)) p=p.2 0
    rw [component_succ]
  have hc2:(actualCutCoord E hE 2 p:ℝ)=p.2 1:=by
    simp only [actualCutCoord,momentumSymbol,if_pos (show ‖p.2‖≤p.1∧p.1≤E from ⟨hf,h1⟩),Complex.ofReal_re]
    change component (Fin.succ (1:Fin 3)) p=p.2 1
    rw [component_succ]
  simp only [actualTransverseCropSymbol,energySymbol,if_pos h1,actualScalarIntervalSymbol,hc1,hc2,if_pos (And.intro ha hb),if_pos (And.intro hc hd),mul_one]

variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S:JointSpectrum H}
 [Group L] [TopologicalSpace L] (A:LorentzAction S L)

end XuGap
