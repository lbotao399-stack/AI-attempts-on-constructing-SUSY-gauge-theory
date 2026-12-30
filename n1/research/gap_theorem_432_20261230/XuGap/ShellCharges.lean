import XuGap.InteriorCharge
import XuGap.ShellEstimate
import XuGap.TimelikeAlgebra

/-!
# Timelike compression and the two concrete variations
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable {D : Submodule ℂ H} {T : Superalgebra D} {F : ℝ → H →L[ℂ] H}
    {r : EnergyCut (T.P 0) F}

theorem JointInterior.contract (h : JointInterior T r P) {E : ℝ} (he : 0 < E) :
    ‖P E‖ ≤ 1 := by
  apply (P E).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  have hn := norm_inner_le_norm (𝕜 := ℂ) (P E x) x
  have ha : ⟪P E x,x⟫_ℂ = ⟪P E x,P E x⟫_ℂ := by
    rw [← h.hermitian E he (P E x) x,h.idem E he]
  rw [ha,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hn
  nlinarith [norm_nonneg x,norm_nonneg (P E x)]

theorem vacuumRead_bound (X : H →L[ℂ] H) {R : H →L[ℂ] H} (h : ‖R‖ ≤ 1) (v : H) :
    ‖R (X v)‖ ≤ ‖X‖*‖v‖ := by
  refine (R.le_of_opNorm_le h _).trans ?_
  rw [one_mul]
  exact X.le_opNorm v

variable [CompleteSpace H]

theorem JointInterior.charge_actions (h : JointInterior T r P)
    (v : D) (hv : T.P 0 v = 0) (i : Fin 2) {E : ℝ} (he : 0 < E) :
    (‖T.bandQ r i E‖ ≤ 2*√E ∧ T.bandQ r i E v = 0 ∧ Commute (P E) (T.bandQ r i E)) ∧
    (‖T.bandBar r i E‖ ≤ 2*√E ∧ T.bandBar r i E v = 0 ∧ Commute (P E) (T.bandBar r i E)) := by
  rw [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he.le,dif_pos he.le]
  have n := T.op_norm r he.le i
  have z := T.vacuum_cut (r := r) he v hv i
  have k := h.commute he i
  exact ⟨⟨n.1,z.1,k.1⟩,⟨n.2,z.2,k.2⟩⟩

end XuGap
