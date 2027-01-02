import LocalRatios.Gram

/-! Agreement on positive and negative flags around both ends determines the frozen and live masks, including the threshold itself. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open ActualFiniteSU2OverlapU01 (Link Config advance)
open PhysicalWindows (Coordinate possible activeSet held keep parents liveLinks cell)
open ActualSelectedGramWindowBinding851 Sprint19
variable {l m r : ℕ} [NeZero l] [NeZero m] {I J F : Type}
    (o : Index) {s s' : Finset (Site m)} {t t' : Finset (Link (l*m))}
    {a b : Coordinate (l*m)} {r₀ : ℝ}

theorem sees (le : r₀ ≤ r) {z : Site m}
    (h : (nativeSupDist (cell l m o a) z : ℝ) ≤ 10*r₀ ∨
      (nativeSupDist (parent l m o (anchor (advance a.1.1 a.1.2))) z : ℝ) ≤ 10*r₀) :
    nativeSupDist (cell l m o a) z ≤ 1+10*r := by
  have c : 10*r₀ ≤ ((10*r:ℕ):ℝ) := by push_cast; linarith
  rcases h with h|h
  · exact (Nat.cast_le.mp (h.trans c)).trans (Nat.le_add_left _ _)
  exact (distance_add _ _ _).trans (Nat.add_le_add (span_link (l:=a.1) o) (Nat.cast_le.mp (h.trans c)))

theorem decision (le : r₀ ≤ r)
    (h : ∀ z, nativeSupDist (cell l m o a) z ≤ 1+10*r → (z ∈ s ↔ z ∈ s'))
    (u : a.1 ∈ t ↔ a.1 ∈ t') :
    (a.1 ∈ liveLinks l m o s t r₀ ↔ a.1 ∈ liveLinks l m o s' t' r₀) ∧
    (a.1 ∈ PhysicalWindows.frozen l m o s t r₀ ↔ a.1 ∈ PhysicalWindows.frozen l m o s' t' r₀) := by
  classical
  have e : PhysicalWindows.close l m o s r₀ a.1 ↔ PhysicalWindows.close l m o s' r₀ a.1 := by
    constructor
    · rintro ⟨z,p,q⟩
      exact ⟨z,(h z (sees o (a:=a) le q)).mp p,q⟩
    rintro ⟨z,p,q⟩
    exact ⟨z,(h z (sees o (a:=a) le q)).mpr p,q⟩
  simp only [PhysicalWindows.live_iff,PhysicalWindows.frozen,Finset.mem_filter,Finset.mem_sdiff,u,e,
    iff_self,and_self]

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.sees
#print axioms XuGap.LocalRatios.decision
