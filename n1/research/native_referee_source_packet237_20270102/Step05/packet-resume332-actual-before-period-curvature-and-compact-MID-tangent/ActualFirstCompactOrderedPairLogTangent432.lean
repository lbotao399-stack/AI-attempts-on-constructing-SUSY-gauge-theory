import ActualFirstCompactLogLieTangent432
import ActualFrameFlatSignedPathTangent432

/-! The genuine ordered two-hard compact insertion has the sum of
its two literal Lie tangents at identity; the full germ is the
original compact log of ordered exp*exp, not exp(a+b). -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix ContDiff Topology
open Filter
noncomputable section
local notation "V"=>Fin 3→ℝ

def actualFirstCompactOrderedPair432(a b:V)(t:ℝ):SU2:=
  actualFrameExpGroup (t • a)*actualFrameExpGroup (t • b)

theorem actualFirstCompactOrderedPairEntrySmooth432(a b:V)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun t=>fundamental (actualFirstCompactOrderedPair432 a b t) i j):=by
  have ha:ContDiff ℝ ⊤ (fun t:ℝ=>t • a):=contDiff_id.smul contDiff_const
  have hb:ContDiff ℝ ⊤ (fun t:ℝ=>t • b):=contDiff_id.smul contDiff_const
  simp only [actualFirstCompactOrderedPair432,fund_mul,actualFrameExpGroupMatrix,Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact ((actualFrameExpEntrySmooth432 i k).comp ha).mul ((actualFrameExpEntrySmooth432 k j).comp hb)

theorem actualFirstCompactOrderedPairEntryTangent432(a b:V)(i j:Fin 2):
    HasDerivAt (fun t=>fundamental (actualFirstCompactOrderedPair432 a b t) i j) (actualFrameLie (a+b) i j) 0:=by
  have ha(k l:Fin 2):HasDerivAt (fun t:ℝ=>actualFrameExp (t • a) k l) (actualFrameLie a k l) 0:=by
    apply actualFrameExpFirstTangent432
    · simp
    · intro c
      simpa only [Pi.smul_apply,smul_eq_mul,id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (a c)
  have hb(k l:Fin 2):HasDerivAt (fun t:ℝ=>actualFrameExp (t • b) k l) (actualFrameLie b k l) 0:=by
    apply actualFrameExpFirstTangent432
    · simp
    · intro c
      simpa only [Pi.smul_apply,smul_eq_mul,id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (b c)
  simp only [actualFirstCompactOrderedPair432,fund_mul,actualFrameExpGroupMatrix,Matrix.mul_apply]
  have h:HasDerivAt (fun t:ℝ=>∑k:Fin 2,actualFrameExp (t • a) i k*actualFrameExp (t • b) k j)
      (∑k:Fin 2,(actualFrameLie a i k*actualFrameExp ((0:ℝ) • b) k j+actualFrameExp ((0:ℝ) • a) i k*actualFrameLie b k j)) 0:=by
    apply HasDerivAt.fun_sum
    intro k _
    exact (ha i k).mul (hb k j)
  have h0(v:V):actualFrameExp ((0:ℝ) • v)=1:=by
    rw [←actualFrameExpGroupMatrix,zero_smul,actualOldFrameExpZero432,fund_one]
  rw [h0,h0,Finset.sum_add_distrib,←Matrix.mul_apply,←Matrix.mul_apply,Matrix.mul_one,Matrix.one_mul,←Matrix.add_apply,←actualFrameLieAdd432] at h
  exact h

theorem actualFirstCompactOrderedPairLogTangent432(a b:V):
    HasDerivAt (fun t=>actualOldCompactLogVector432 (actualFirstCompactOrderedPair432 a b t)) (a+b) 0:=by
  apply actualFirstCompactLogLieTangent432
  · simp [actualFirstCompactOrderedPair432,actualOldFrameExpZero432]
  · intro i j
    exact (actualFirstCompactOrderedPairEntrySmooth432 a b i j).contDiffAt
  · exact actualFirstCompactOrderedPairEntryTangent432 a b
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactOrderedPairEntryTangent432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactOrderedPairLogTangent432
