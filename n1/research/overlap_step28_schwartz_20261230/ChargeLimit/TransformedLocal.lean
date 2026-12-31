import ChargeLimit.LocalPoly
import ChargeLimit.CompactVectors

/-! A translated and Lorentz-transformed compact word is again a
compact polynomial of a single parity. -/
noncomputable section
open Paper
namespace ChargeLimit.Vacua
open Physical CoreDomain
variable {T : QuantumTheory} (V : Kinematics T) (a : X) (S : Spin)

lemma covariance_grade (l m : Paper.Field) (h : parity m ≠ parity l) :
    covariance S l m = 0 := by
  cases l <;> cases m <;> simp [parity,covariance] at h ⊢

lemma local_transformed_field (T : QuantumTheory) (l : Paper.Field) {f : Test}
    (hf : HasCompactSupport (⇑f)) :
    LocalPoly (∑ m, covariance S l m • T.field m (push a S f)) := by
  obtain ⟨n,hn⟩ := supported.exists (CompactVectors.push_compact a S hf)
  refine ⟨parity l,n,LocalAt.sum _ (fun m _ => ?_)⟩
  by_cases he : parity m = parity l
  · rw [← he]
    exact .smul _ (.field m (supported.within hn))
  rw [covariance_grade S _ _ he,zero_smul]
  exact .zero _

theorem local_transformed {w : Word} (hw : CompactWord w) :
    ∃ B, LocalPoly (T:=T) B ∧ ∀ u, act V a S (product T w u) = B (act V a S u) := by
  induction w with
  | nil => exact ⟨1,⟨false,0,.one⟩,fun _ => rfl⟩
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    obtain ⟨B,hb,he⟩ := ih (compact_tail hw)
    refine ⟨_,(local_transformed_field a S T l (compact_head hw)).mul hb,fun u => ?_⟩
    simp only [product,Module.End.mul_apply,covariance_D,he,LinearMap.sum_apply,LinearMap.smul_apply]

end ChargeLimit.Vacua
