import XuGap.ActualCommonRNSpectralCompactUnitOriginal
noncomputable section
open Set Filter MeasureTheory Topology
namespace XuGap
theorem actualCompactUnit_ennMono: Monotone fun n p=>ENNReal.ofReal (actualCompactUnit n p):=by
  intro n m h p
  exact ENNReal.ofReal_le_ofReal (actualCompactUnit_mono h p)
theorem actualCompactUnit_ennSup (p:FourMomentum):
    (⨆ n,ENNReal.ofReal (actualCompactUnit n p))=1:=by
  apply le_antisymm
  · apply iSup_le
    intro n
    simpa using ENNReal.ofReal_le_ofReal (actualCompactUnit_le n p)
  · obtain ⟨n,hn⟩:∃ n,actualCompactUnit n p=1:=(actualCompactUnit_eventual p).exists
    exact (show (1:ENNReal)=ENNReal.ofReal (actualCompactUnit n p) by simp [hn]).le.trans (le_iSup (fun n:ℕ=>ENNReal.ofReal (actualCompactUnit n p)) n)
#print axioms XuGap.actualCompactUnit_ennMono
#print axioms XuGap.actualCompactUnit_ennSup
end XuGap
