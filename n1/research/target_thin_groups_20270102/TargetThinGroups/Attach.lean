import TargetThinGroups.Ready

/-! Fill the per-root field of charged directly with the original running ratios and one scale-polynomial estimate. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
open Finset
variable {b₀ b₁ b₂ u : ℝ}
def initial (M : ℕ → ℝ) (l : ℕ) (i : ℕ) := M i / M l

theorem allocate (e : spaced M L₀) (s : regular X M L₀ l) (hq : l ≤ q)
    (hn : l ≤ n) (S : ℕ → Finset ℕ)
    (a : raw X M L₀ J₀ p₀ g₀ h₀ D c C (spectator 1 C)
      (radius C (slow 1 (X q))) q l n)
    (f : g₀ l ≤ ordinary C (spectator 1 C) (M l) +
      thin C (radius C (slow 1 (X q))) (slow 1 (X q)) (M l) (M q))
    (m : u ≤ b₀ + b₁ * (g₀ l + h₀ l) +
      b₂ * varying_sum L₀ J₀ D c M (initial M l) p₀ g₀ h₀ l n S) :
    allocation D c 2 1 C (slow 1 (X q)) b₀ b₁ b₂ M l q u :=
  ⟨n,p₀,g₀,h₀,initial M l,S,L₀,J₀,hn,supply s.1 s.2 hq a,f,relative e l n,m⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.initial
#print axioms TargetThinGroups.allocate
