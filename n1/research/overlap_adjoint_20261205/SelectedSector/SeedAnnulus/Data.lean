import SeedAnnulus.Rooted

/-! The two full flat operators act on the same doubled two-form coordinate set. Both linear arrays can be extended to the full admitted torus. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualOwnerMismatchDefectPrice851 Matrix
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {L u ε t : ℝ} (D : Rows F B C K)

structure Flat (F B C K : Type) [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] where
  M : Matrix (InputRow F B) (CC C) ℝ
  N : Matrix K (CC C) ℝ
  input : InputRow F B → ℝ
  output : CC C → ℝ
  sum : Mᵀ*M+Nᵀ*N = 1
  exactRow : Mᵀ *ᵥ input = output

def fromForms {A W : Type} [Fintype A] [Fintype W] [DecidableEq F]
    {P : Matrix (FC F) (F × Fin 3) ℝ} {H : Matrix (F × Fin 3) (F × Fin 3) ℝ}
    {R : Matrix (CC C) (C × Fin 3) ℝ} {G : Matrix (C × Fin 3) (C × Fin 3) ℝ}
    (T : Matrix (F × Fin 3) (C × Fin 3) ℝ) (d : Matrix (C × Fin 3) (BC B) ℝ)
    (κ : ℝ) (d₂ : Matrix K (C × Fin 3) ℝ) (S : Matrix K K ℝ)
    (d₁ : Matrix (F × Fin 3) A ℝ) (d₀ : Matrix (BC B) W ℝ)
    (Q : Matrix (BC B) A ℝ) (ψ : Matrix W A ℝ) (Qr : Matrix (BC B) A ℝ)
    (h : Inverse P H) (h' : Inverse R G) (hk : 0 < κ)
    (factor : d₂ᵀ*(Sᵀ*S)*d₂ = (Rᵀ*R)*deficit T d κ H G*(Rᵀ*R))
    (chain : Tᵀ*d₁ = d*Q) (closed : d*d₀ = 0) (root : Qr = Q+d₀*ψ)
    (x : A → ℝ) (y : BC B → ℝ) : Flat F B C (CC C ⊕ K) where
  M := flatM T d κ P H R
  N := flatN d₂ S R G
  input := firstOrder κ d₁ Qr P x y
  output := (R*d) *ᵥ y
  sum := isometry T d κ d₂ S h h' hk factor
  exactRow := cancellation T d κ d₁ d₀ Q ψ Qr h hk chain closed root x y

structure Patch (q : C) (L u ε : ℝ) where
  base : Flat F B C K
  first : ∀ i a, Transport D.M base.M (q,i,a) L u ε
  second : ∀ i a, Transport D.N base.N (q,i,a) L u ε
  linear : ∀ p, |base.input p| ≤ L*u
  input : ∀ i a p, D.M p (q,i,a) ≠ 0 → |eAll D p-base.input p| ≤ L*u^2
  output : ∀ i a, |D.coarse (q,i,a)-base.output (q,i,a)| ≤ L*u^2

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Flat
#print axioms XuGap.SeedAnnulus.fromForms
#print axioms XuGap.SeedAnnulus.Patch
