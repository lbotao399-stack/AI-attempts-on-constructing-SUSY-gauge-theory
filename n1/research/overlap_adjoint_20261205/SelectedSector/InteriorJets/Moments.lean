import InteriorJets.Multiplicity

/-! Convert the cost of repeated reads to a finite increase of the span moment. The exponential reserve remains available for connectivity and distinct events. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open ConnectedGas OccupiedCover
theorem rate_bound {H D C N t a : ℝ}
    (hh : 0 ≤ H) (hd : 0 ≤ D) (hc : 0 ≤ C) (hn : 0 ≤ N) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (bound : a ≤ N*t) (p m : ℕ) :
    (4 * (H*(D*(t+1)^p)) * a + C*(t+1)^(p+1))^m ≤
      (4*(H*D)*N + C)^m * (t+1)^((p+1)*m) := by
  rw [pow_mul,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have h := bound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hn)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 4 * (H*(D*(t+1)^p)) by positivity)) _).trans_eq ?_
  rw [pow_succ]
  ring

open SignedRows RetainedPaths ConnectedGas
open GroupedPaths OccupiedCover PhysicalKeys
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {a L m : ℕ} [NeZero m] [NeZero L] (root : I → Site (L*m)) (old : I → Finset (Site (L*m)))
    {U : Ω → ActualFiniteSU2OverlapU01.Config (L*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)}
    {Z : Y → ActualFiniteSU2OverlapU01.Site (L*m)} {D : letter A C k → chains (L*m)}

variable [LinearOrder Y] {δ : ℝ}
    (assignment : assigned A C k U X Z a D)
    (o : Index) (H j b : ℕ) (z : Site m)

    (pos : 0 < b) (fine : a ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
open Guarded
variable {J : Type} [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (L*m))

omit [LinearOrder Y] in
theorem raise_moment (j i f : ℕ)
    (v : orders (PhysicalKeys.roster A C k key s q h)) :
    testWeight A C k key old o H j b a z δ i X D v *
        (((∑ n, ConnectedGas.size A C k key old a D (v.2 n):ℕ):ℝ) + 1)^f =
      testWeight A C k key old o H (j+f) b a z δ i X D v := by
  simp only [testWeight,article]
  split
  · rw [pow_add]
    ring
  · rw [zero_mul]

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.rate_bound
#print axioms XuGap.InteriorJets.raise_moment
