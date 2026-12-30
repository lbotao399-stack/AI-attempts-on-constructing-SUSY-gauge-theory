import EbWTime
import EbWExtend
import EbEnd

/-! Unique scalar input to the smooth-field constructor. -/
noncomputable section
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate

theorem words : WordClaim := by
  intro T I E K s h p a
  obtain ⟨B,⟨b,d⟩,_⟩ := extend E K h p
  have t := weak_time h b d a
  refine ⟨B,⟨b,t,scalar s t d⟩,fun A u => ?_⟩
  refine unique h u.1 b (fun V => ?_) d
  obtain ⟨N,q⟩ := u.2.2 V
  exact ⟨N,0,q⟩

#print axioms WordEstimate.words
end WordEstimate
