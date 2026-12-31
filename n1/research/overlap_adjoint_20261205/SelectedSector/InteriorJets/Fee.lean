import InteriorJets.Moments
import Guarded.Bill

/-! Reinsert the retained path fee after paying for the differentiated choices. The connected majorant changes only its moment and one scalar factor. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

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

variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 ≤ s) (hh : 0 ≤ h) {c d₁ H₁ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d₁) (hH : 0 ≤ H₁)

include assignment pos fine base occ hw hs hh hc hd hH in
theorem fee_moment (p m₀ i : ℕ) (v : orders (PhysicalKeys.roster A C k key s q h)) :
    let t : ℝ := ∑ n, (ConnectedGas.size A C k key old a D (v.2 n):ℝ)
    let g := queries A C k key (s := s) (q := q) (h := h) old o H b a links X D
    let E := enlarged A C k key old o (H+600) b a X D
    let W := testWeight A C k key old o (H+600) j b a z δ i X D v
    W * Real.exp (coverNumber b (carrier E v.2)) *
      ((4*(H₁*(d₁*(t+1)^p))*(∑ n, ((g (v.2 n)).guards.length:ℝ)) + c*(t+1)^(p+1))^m₀ *
        fee A C k key w D v) ≤
    (4*(H₁*d₁)*multiplier L H b + c)^m₀ *
      wholePrice E z b (net A C k key D w)
        (ConnectedGas.size A C k key old a D) (j+(p+1)*m₀) (δ+1) i v := by
  intro t g E W
  have e := word_count A C k key root old assignment o H b pos fine base occ links v.2
  rw [Nat.cast_sum] at e
  have h := rate_bound hH hd hc (Nat.cast_nonneg _) (by positivity) (by positivity) e p m₀
  have hw' : 0 ≤ W := testWeight_nn A C k key old o _ j b z i X D v
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (fee_nn A C k key w hw hs hh D v))
    (mul_nonneg hw' (Real.exp_pos _).le)).trans_eq ?_
  rw [← restore_fee,← raise_moment,Nat.cast_sum]
  unfold W E
  ac_rfl

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.fee_moment
