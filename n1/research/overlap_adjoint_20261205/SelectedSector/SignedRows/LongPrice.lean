import SignedRows.TermCover
import SignedRows.LengthClass

/-! At a radius paying the cover exponent, each long read retains a quarter of its true length. The other half of its price pays the tail of the long classes. -/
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

def longPrice (A : Entry Ω α) (χ : ℝ) (p : A.Path) :=
  Real.exp (2*χ+α*A.length p/2)*A.bound p

theorem longPrice_nn (χ : ℝ) (p : A.Path) : 0 ≤ longPrice A χ p :=
  mul_nonneg (Real.exp_pos _).le (A.nn p)

theorem routed.paid (a : routed U x y A) (b : ℕ) (hb : 0 < b) {χ : ℝ}
    (hc : 0 ≤ χ) (h : 8*χ ≤ α*b) (p : A.Path) :
    (∀ u, A.value u p = 0) ∨
    ∃ xs ys : List (Site m), routedCover U x y b A p xs ys ∧
      ∀ u, Real.exp (χ*(2+xs.length+ys.length)) *
        (Real.exp (α*A.length p/4)*‖A.value u p‖) ≤ longPrice A χ p := by
  rcases a.cover b hb p with e|⟨xs,ys,q,l,r⟩
  · exact Or.inl e
  refine Or.inr ⟨xs,ys,q,fun u => ?_⟩
  rw [longPrice,← mul_assoc,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [cover_charge hb hc h xs ys l r]))
    (A.controls u p) (norm_nonneg _) (Real.exp_pos _).le

abbrev longClass (A : Entry Ω α) (k : ℕ) := {p : A.Path | k ≤ lengthClass A p}

theorem long_cap (A : Entry Ω α) (ha : 0 ≤ α) (χ : ℝ) (k : ℕ) (p : ↥(longClass A k)) :
    longPrice A χ p.val ≤ Real.exp (2*χ-(k:ℝ)/2)*A.weight p.val := by
  have c : k ≤ lengthClass A p.val := p.property
  have v : (k:ℝ) ≤ α*A.length p.val := (Nat.cast_le.mpr c).trans
    (Nat.floor_le (mul_nonneg ha (A.len _)))
  rw [longPrice,Entry.weight,← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [v])) (A.nn _)

theorem long_total (A : Entry Ω α) (ha : 0 ≤ α) (χ : ℝ) (k : ℕ) :
    Summable (fun p : ↥(longClass A k) => longPrice A χ p.val) ∧
    (∑' p : ↥(longClass A k), longPrice A χ p.val) ≤ Real.exp (2*χ-(k:ℝ)/2)*A.total := by
  have t := (A.finite.subtype (longClass A k)).mul_left (Real.exp (2*χ-(k:ℝ)/2))
  have sm : Summable (fun p : ↥(longClass A k) => longPrice A χ p.val) :=
    Summable.of_nonneg_of_le (fun p => longPrice_nn χ p.val) (long_cap A ha χ k) t
  refine ⟨sm,(sm.tsum_le_tsum (long_cap A ha χ k) t).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le A.weight (longClass A k)
    A.weight_nn A.finite) (Real.exp_pos _).le

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.longPrice
#print axioms XuGap.SignedRows.longPrice_nn
#print axioms XuGap.SignedRows.routed.paid
#print axioms XuGap.SignedRows.longClass
#print axioms XuGap.SignedRows.long_cap
#print axioms XuGap.SignedRows.long_total
