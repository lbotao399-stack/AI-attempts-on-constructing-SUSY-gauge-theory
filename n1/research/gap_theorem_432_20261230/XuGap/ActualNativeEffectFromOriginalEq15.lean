import XuGap.ActualNativeEffectTrueCut
import XuGap.ActualOriginalColumnTailFromRows
import XuGap.ActualOriginalSquareAverage

noncomputable section

open Filter Topology MeasureTheory

open scoped InnerProductSpace

namespace XuGap

namespace ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)

variable (F G : ℕ→Module.End ℂ S.resolution.smooth)

variable (HF : OriginalRowModel S e hp F) (HG : OriginalRowModel S e hp G)

variable (hFG : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)

def actualOriginalRowBlocks (A : ℕ→Module.End ℂ S.resolution.smooth)
    (HA : OriginalRowModel S e hp A) : NativeCutBlocks S e :=
  actualOriginalNativeBlocks S e (fun i=>(hp i).le) A HA.bounds.1 HA.bounds.2

def actualOriginalNativeField (A : ℕ→Module.End ℂ S.resolution.smooth)
    (HA : OriginalRowModel S e hp A) :
    Module.End ℂ (actualJointSpectrum U S e (fun i=>(hp i).le) hp).resolution.smooth :=
  nativeFieldAct U S e (fun i=>(hp i).le) hp (actualOriginalRowBlocks S e hp A HA) HA.degree HA.rows

end ActualUltraPreHilbert

end XuGap
