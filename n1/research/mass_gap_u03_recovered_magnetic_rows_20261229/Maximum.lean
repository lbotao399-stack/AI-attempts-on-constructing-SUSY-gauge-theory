import Recovered.Output

/-! Choose the terminal price from the primitive bounds before the terminal lattice and retained degrees. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteBudgetRead948
variable {M L : Type}
open XuGap.ActualStationaryCompleteGeneratedRead948
variable {E : Chart n M}
open XuGap.ActualStationaryReflectedPair948
open XuGap.ActualStationaryJetReality948 XuGap.ActualNativeQuaternionicMatrix
variable {V : Data E A} {B : ℝ}

def capped (V : Data E A) (B : ℝ) : Prop :=
  V.H.cap ≤ B ∧ V.U.cap ≤ B ∧ V.Z.cap ≤ B ∧ V.D.cap ≤ B ∧ V.G.price ≤ B ∧ V.T.cap ≤ B

def common (B : ℝ) := generatedPrice B B B B B B

omit [NeZero n] in
theorem cap_nonneg (u : Piece E) : 0 ≤ u.cap :=
  add_nonneg (add_nonneg u.coeff.h0 u.coeff.h1) u.coeff.h2

theorem common_nonneg (h : 0 ≤ B) : 0 ≤ common B := by
  unfold common generatedPrice rawPrice coarsePrice inversePrice
  positivity

theorem cap_price (g : capped V B) : V.price ≤ common B := by
  rcases g with ⟨i,j,k,l,m,t⟩
  have h₀ := cap_nonneg V.H
  have h₁ := cap_nonneg V.U
  have h₂ := cap_nonneg V.Z
  have h₃ := cap_nonneg V.D
  have h₄ := (gram_edges V.G).1
  have h₅ : 0 ≤ V.T.cap := V.T.coeff.h2
  have h := h₀.trans i
  unfold Data.price common generatedPrice rawPrice coarsePrice inversePrice
  gcongr

theorem actual_common (g : capped V B)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (f : 2*markPrice s ≤ n) :
    edges V.raw (common B * markPrice s * (n:ℝ)⁻¹^2) := by
  rw [mul_assoc]
  exact widen (actual_edges V q f)
    (mul_le_mul_of_nonneg_right (cap_price g) (measured_nonneg s n))

#print axioms XuGap.MagneticGrid.Recovered.capped
#print axioms XuGap.MagneticGrid.Recovered.common
#print axioms XuGap.MagneticGrid.Recovered.cap_nonneg
#print axioms XuGap.MagneticGrid.Recovered.common_nonneg
#print axioms XuGap.MagneticGrid.Recovered.cap_price
#print axioms XuGap.MagneticGrid.Recovered.actual_common

end XuGap.MagneticGrid.Recovered
end
