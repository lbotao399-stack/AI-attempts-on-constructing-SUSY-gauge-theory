import TargetThinGroups.Allocation
import TargetThinVolume.Root

/-! Keep the original complex series and majorize its rooted charges by the group recursion. The vacuum is not divided out at a root. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology Finset TargetThinQuotient
variable {K D c B C P F b₀ b₁ b₂ : ℝ} {l q : ℕ} {M x₀ : ℕ → ℝ}
open TargetThinVolume
variable {E : Type} [Fintype E] {k m : ℕ} {w R U : ℝ} {Z v : ℂ}
def charged (E : Type) [Fintype E] (k m : ℕ)
    (D c K B C P b₀ b₁ b₂ : ℝ) (M : ℕ → ℝ) (l q : ℕ) (w R U : ℝ) (Z v : ℂ) : Prop :=
  ∃ (I : Type) (G : I → E → Finset (Fin k)) (F : I → E → Finset (Fin m))
      (d : Finset (Fin k) → ℝ) (α : I → ℝ) (z : Finset I → ℂ) (t : E → I → ℝ),
    ready d w ∧ (∀ i, 0 ≤ α i) ∧
    (∀ S, z S ≠ 0 → exactCover S G ∧ exactCover S F ∧
      ‖z S‖ ≤ (‖Z‖ * U ^ Fintype.card E) * ∏ i ∈ S, α i) ∧
    (∀ i, α i * TargetThinVolume.cost d (radius C P) (spectator B C) R G F i ≤ ∑ x, t x i) ∧
    (∀ x, ∀ S : Finset I, allocation D c K B C P b₀ b₁ b₂ M l q (∑ i ∈ S, t x i)) ∧
    Tendsto (fun S : Finset I => ∑ T ∈ S.powerset, z T) atTop (𝓝 v)

theorem discharge (a : ∀ i ≥ l, prepared 1 D (c/2) 1 B (M i))
    (e : ∀ i ≥ l, eligible D c K (M i))
    (hd : 0 ≤ D) (hc : 0 < c) (hb : 0 ≤ B) (hC : 1 ≤ C)
    (t : ∀ i ≥ l, 3 * M i ≤ M (i+1)) (hq : l ≤ q) (p8 : 8 ≤ P)
    (f : 0 ≤ b₁) (r : 0 ≤ b₂)
    (h : charged E k m D c K B C P b₀ b₁ b₂ M l q w R U Z v) :
    series E k m w (radius C P) (spectator B C) R U (cap b₀ b₁ b₂) Z v := by
  obtain ⟨I,G,F,d,α,z,u,w,p,s,j,wit,b⟩ := h
  exact rooted w p s u j
    (fun x S => pay_account a le_rfl hd (half_pos hc) zero_le_one hb hC t hq p8 f r
      (normalize_account e hc r (wit x S))) b

end
end TargetThinGroups

#print axioms TargetThinGroups.charged
#print axioms TargetThinGroups.discharge
