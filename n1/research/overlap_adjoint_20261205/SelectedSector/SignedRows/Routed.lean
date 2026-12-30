import SignedRows.ReverseRoute

/-! Each nonvanishing term reads at most two signed walks from row to column, each within the charged length. Keeping both walks permits grouped subtractions. -/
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

def routed (U : Ω → Config m) (x y : Site m) (A : Entry Ω α) : Prop :=
  ∀ p, (∀ u, A.value u p = 0) ∨
    ∃ r t : List Step, endSigned x r = y ∧ endSigned x t = y ∧
      (r.length:ℝ) ≤ A.length p ∧ (t.length:ℝ) ≤ A.length p ∧
      ∀ u v, (∀ l ∈ actualRouteReads x r ++ actualRouteReads x t, U u l = U v l) →
        A.value u p = A.value v p

theorem routed.empty : routed U x y (Entry.empty Ω α) := fun p => nomatch p

theorem routed.constant (a : ℂ) : routed U x x (Entry.constant Ω α a) :=
  fun _ => Or.inr ⟨[],[],rfl,rfl,by simp [Entry.constant],by simp [Entry.constant],
    fun _ _ _ => rfl⟩

theorem routed.collect {E : I → Entry Ω α} (h : ∀ i, routed U x y (E i))
    (sm : Summable (fun i => (E i).total)) : routed U x y (Entry.collect E sm) :=
  fun p => h p.1 p.2

theorem routed.combine (a : routed U x y A) (b : routed U x y B) :
    routed U x y (A.combine B) := by
  rintro (p|p)
  · exact a p
  · exact b p

theorem routed.conjugate (a : routed U x y A) : routed U x y A.conjugate := by
  intro p
  rcases a p with h|⟨r,t,er,et,br,bt,eq⟩
  · exact Or.inl fun u => by simp only [Entry.conjugate,h,star_zero]
  exact Or.inr ⟨r,t,er,et,br,bt,fun u v h => congrArg star (eq u v h)⟩

theorem routed.reverse (a : routed U x y A) : routed U y x A := by
  intro p
  rcases a p with h|⟨r,t,er,et,br,bt,eq⟩
  · exact Or.inl h
  refine Or.inr ⟨backwards r,backwards t,er ▸ backwards_site x r,et ▸ backwards_site x t,
    by rw [backwards_length]; exact br,by rw [backwards_length]; exact bt,fun u v e => eq u v ?_⟩
  have ar := backwards_reads x r
  have at' := backwards_reads x t
  rw [er] at ar
  rw [et] at at'
  simpa only [ar, at', List.mem_append, List.mem_reverse] using e

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.routed
#print axioms XuGap.SignedRows.routed.empty
#print axioms XuGap.SignedRows.routed.constant
#print axioms XuGap.SignedRows.routed.collect
#print axioms XuGap.SignedRows.routed.combine
#print axioms XuGap.SignedRows.routed.conjugate
#print axioms XuGap.SignedRows.routed.reverse
