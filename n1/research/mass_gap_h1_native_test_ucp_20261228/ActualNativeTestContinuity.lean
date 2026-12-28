import XuGap.ActualNativeTestColumn
import Mathlib.Analysis.LocallyConvex.WithSeminorms
noncomputable section
open Filter Topology
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable (B : V → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
omit [TopologicalSpace V] [IsTopologicalAddGroup V] in
theorem nativeTestColumn_cost (m : ℕ) (x : Hilbert U S e he) (f : V) (C : ℝ)
    (hC : ∀ l i, ‖(B f).data l m i‖≤C) :
    ‖nativeTestColumn U S e he B ha hs m x f‖≤C*‖x‖ := by
  let L := nativeActualLimitBlocks U S e he (B f)
  have hlim : Tendsto (fun n => ‖L.op n m‖) atTop (𝓝 ‖L.out m‖) := (L.out_tendsto m).norm
  have hb : ‖L.out m‖ ≤ C := le_of_tendsto hlim (Eventually.of_forall fun n =>
    nativeLimitBlock_cost U S e he (B f) n m C (hC n))
  exact (L.out m).le_of_opNorm_le hb x

theorem nativeTestColumn_continuous (m : ℕ) (x : Hilbert U S e he) (P : V → ℝ)
    (hP : Continuous P) (hP0 : P 0=0)
    (hB : ∀ f l i, ‖(B f).data l m i‖≤P f) :
    Continuous (nativeTestColumn U S e he B ha hs m x) := by
  let L := nativeTestColumn U S e he B ha hs m x
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hlim : Tendsto (fun f => P f*‖x‖) (𝓝 0) (𝓝 0) := by
    have hh : Tendsto P (𝓝 (0:V)) (𝓝 (P 0)) := hP.continuousAt.tendsto
    simpa [hP0] using hh.mul_const ‖x‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun f => nativeTestColumn_cost U S e he B ha hs m x f (P f) (hB f)) hlim
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_cost
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_continuous
end ActualUltraPreHilbert
end XuGap
