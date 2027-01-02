import SignedRows.WalkCover
import SignedRows.Routed

/-! Both original walks share their first site. The set of stored links is covered by their connected chains, even when the two paths wind differently on the finite torus. -/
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

def routedCover (U : Ω → Config m) (x y : Site m) (b : ℕ) (A : Entry Ω α) (p : A.Path)
    (xs ys : List (Site m)) : Prop :=
  ((x::xs).IsChain (fun u v => nativeSupDist (anchor u) (anchor v) ≤ b)) ∧
  ((x::ys).IsChain (fun u v => nativeSupDist (anchor u) (anchor v) ≤ b)) ∧
  covered b (x::xs) y ∧ covered b (x::ys) y ∧
  (∀ u v, (∀ l : Link m, (covered b (x::xs) l.1 ∨ covered b (x::ys) l.1) →
    U u l = U v l) → A.value u p = A.value v p)

theorem routed.cover (a : routed U x y A) (b : ℕ) (hb : 0 < b) (p : A.Path) :
    (∀ u, A.value u p = 0) ∨
    ∃ xs ys : List (Site m), routedCover U x y b A p xs ys ∧
      (xs.length:ℝ)*b ≤ A.length p ∧ (ys.length:ℝ)*b ≤ A.length p := by
  rcases a p with e|⟨r,t,er,et,ar,at',h⟩
  · exact Or.inl e
  obtain ⟨xs,c⟩ := cover_walk b hb x r
  obtain ⟨ys,d⟩ := cover_walk b hb x t
  refine Or.inr ⟨xs,ys,⟨c.chain,d.chain,er ▸ c.finish,et ▸ d.finish,?_⟩,
    (show (xs.length:ℝ)*b ≤ r.length by exact_mod_cast c.size).trans ar,
    (show (ys.length:ℝ)*b ≤ t.length by exact_mod_cast d.size).trans at'⟩
  intro u v hv
  apply h
  intro l hl
  apply hv
  exact (List.mem_append.mp hl).imp (fun z => (c.links l z).1) (fun z => (d.links l z).1)

omit [NeZero m] in
theorem cover_charge {d χ : ℝ} {b : ℕ} (hb : 0 < b) (hc : 0 ≤ χ) (h : 8*χ ≤ α*b)
    (xs ys : List (Site m)) (u : (xs.length:ℝ)*b ≤ d) (v : (ys.length:ℝ)*b ≤ d) :
    χ*(2+xs.length+ys.length) ≤ 2*χ + α*d/4 := by
  have n : 0 ≤ α := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) h) (by exact_mod_cast hb)
  have l : 8*χ*xs.length ≤ α*d := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) xs.length)).trans
    (by rw [mul_assoc,mul_comm (b:ℝ)]; exact mul_le_mul_of_nonneg_left u n)
  have r : 8*χ*ys.length ≤ α*d := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) ys.length)).trans
    (by rw [mul_assoc,mul_comm (b:ℝ)]; exact mul_le_mul_of_nonneg_left v n)
  linarith only [l,r]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.routedCover
#print axioms XuGap.SignedRows.routed.cover
#print axioms XuGap.SignedRows.cover_charge
