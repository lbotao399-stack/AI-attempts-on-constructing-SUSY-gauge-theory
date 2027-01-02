import SignedRows.Routed

/-! Align the first walks of the two factors and the second walks of the same two factors. No number of defect factors increases the number of walks required. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω I J K : Type} {α : ℝ} {U : Ω → Config m}
  {x y z : Site m} {A B : Entry Ω α}

theorem routed.concat (a : routed U x y A) (b : routed U y z B) :
    routed U x z (A.concat B) := by
  rintro ⟨p,q⟩
  rcases a p with h|⟨r,t,er,et,br,bt,ea⟩
  · exact Or.inl fun u => by simp only [Entry.concat, h, zero_mul]
  rcases b q with h|⟨s,w,es,ew,bs,bw,eb⟩
  · exact Or.inl fun u => by simp only [Entry.concat, h, mul_zero]
  refine Or.inr ⟨r++s,t++w,by rw [endSigned_append,er,es],by rw [endSigned_append,et,ew],
    by rw [List.length_append, Nat.cast_add]; exact add_le_add br bs,
    by rw [List.length_append, Nat.cast_add]; exact add_le_add bt bw,fun u v h => ?_⟩
  rw [routeReads_append, routeReads_append, er, et] at h
  simp only [List.mem_append] at h
  refine congrArg₂ (· * ·) (ea u v ?_) (eb u v ?_)
  · intro l hl
    rcases List.mem_append.mp hl with g|g
    · exact h l (.inl (.inl g))
    · exact h l (.inr (.inl g))
  · intro l hl
    rcases List.mem_append.mp hl with g|g
    · exact h l (.inl (.inr g))
    · exact h l (.inr (.inr g))

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.routed.concat
