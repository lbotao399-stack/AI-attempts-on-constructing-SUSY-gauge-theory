import SeedJets.Enforced

/-! One rate covers all five profile families. Fine U and the shared predictor outcome remain fixed. Only moving noise and active displacements need derivative data. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget ActualFiniteSU2OverlapU01 Filter Topology WickJets
open FrozenLog (Profile)
open PatchGap (Plaquette)
variable {l m : ℕ} [NeZero l] [NeZero m] {t r : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    (χ : Profile) {c D W : ℝ} {A : Config (l*m)} {Q : Config m}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {N : ℕ} {L B : ℝ}
    {U : E → Config m} {a : E → Link (l*m) → Fin 3 → ℝ}

def profileRate (N : ℕ) (L B : ℝ) (hW : 0 < W) :=
  max (ProtectedIntegral.charge N L B)
    (max (ProtectedIntegral.charge N L (haarCap N))
      (ProtectedIntegral.charge N L (noiseCap χ N hW)))

theorem rate_nn (N : ℕ) (hL : 0 ≤ L) (hB : 1 ≤ B) (hW : 0 < W) :
    0 ≤ profileRate χ N L B hW :=
  le_max_of_le_left (ProtectedIntegral.charge_nn N hL hB)

theorem profile_price (ht : 0 < t) (lt : t ≤ 1) (hW : 0 < W) (hL : 0 ≤ L)
    (cap : ProtectedIntegral.Uniform N c B)
    (noise : ∀ b, HeldChart.speed N u t L (fun w => four (U w b * (Q b)⁻¹)))
    (links : ∀ e ∈ reg, HeldChart.speed N u t L (fun w => a w e)) (i : Profiles l m reg) :
    priced N u (profileRate χ N L B hW) 1
      (fun w => profile χ D W c t fine block covered reg A (U w) Q (a w) i) := by
  have hn := rate_nn χ N hL cap.1 hW
  have fixed (z : ℂ) (h : ‖z‖ ≤ 1) : priced N u (profileRate χ N L B hW) 1 (fun _ => z) :=
    (priced.const N u hn z).enlarge hn le_rfl (norm_nonneg _) h
  rcases i with p|b|x|e|e
  · exact fixed _ (factor_unit _ _ _ _)
  · exact (noise_price χ hW ht hL (decide (b ∈ block))
      (fun w => U w b * (Q b)⁻¹) (noise b)).enlarge
      (ProtectedIntegral.charge_nn _ hL (noise_le χ N hW))
      (le_max_of_le_right (le_max_right _ _)) zero_le_one le_rfl
  · exact fixed (test covered A t x) (by classical unfold test; split <;> simp)
  · exact (ProtectedIntegral.price ht hL cap (links _ e.property)).enlarge
      (ProtectedIntegral.charge_nn _ hL cap.1) (le_max_left _ _) zero_le_one le_rfl
  exact (haar_price lt hL (links _ e.property)).enlarge
    (ProtectedIntegral.charge_nn _ hL (haar_le N)) (le_max_of_le_right (le_max_left _ _))
    zero_le_one le_rfl

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.profileRate
#print axioms XuGap.SeedJets.rate_nn
#print axioms XuGap.SeedJets.profile_price
