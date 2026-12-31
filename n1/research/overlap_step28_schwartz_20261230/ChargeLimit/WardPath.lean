import ChargeLimit.WardEpsilon

/-! Differentiate in an arbitrary direction of the joint test.
All position sums remain finite at this step. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
open LineDeriv

def diff (v : Points k) (f : 𝓢(Points k,ℂ)) : 𝓢(Points k,ℂ) := ∂_{v} f

lemma diff_supported (hf : TimeOrdered f) (v : Points k) : TimeOrdered (diff v f) :=
  ⟨IsCompact.of_isClosed_subset hf.1 (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset v f),
    (SchwartzMap.tsupport_lineDerivOp_subset v f).trans hf.2⟩

lemma shift_derivative (f : 𝓢(Points k,ℂ)) (x v : Points k) (t : ℝ) :
    HasDerivAt (fun s => shift f (-v) s x) (shift (diff v f) (-v) t x) t := by
  have hd : HasDerivAt (fun s : ℝ => x - s • (-v)) v t := by
    simpa only [one_smul,neg_neg] using! (((hasDerivAt_id' t).smul_const (-v)).const_sub x)
  exact ((f.smooth 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd

def path (L : Regulators) (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (v : Points k)
    (n : ℕ) (t : ℝ) :=
  L.correlation l (shift f (-v) t) n

theorem path_derivative (L : Regulators) (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ))
    (v : Points k) (n : ℕ) (t : ℝ) :
    HasDerivAt (path L l f v n) (path L l (diff v f) v n t) t := by
  unfold path Regulators.correlation latticeCorrelation
  apply HasDerivAt.fun_sum
  intro x _
  exact ((shift_derivative f (fun i => position (L.a n) (x i)) v t).const_mul _).mul_const _

@[simp] lemma path_zero (L : Regulators) (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ))
    (v : Points k) (n : ℕ) :
    path L l f v n 0 = L.correlation l f n := by rw [path,shift_zero]

end ChargeLimit.LatticeWard
