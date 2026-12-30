import ParityRank.Sectors
import ParityRank.TrueReading

/-! The same observer is large on both chiral subspaces, using only a comparison on the inverse. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]
  {β m u v j : ℝ} {h r : ℕ} {μ : ℂ}
variable (p : Draw n α h) {τ s : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ] {z c : ℝ}
  (W A : Matrix γ (Slot n) ℂ) (R S : Matrix α γ ℂ)

def Draw.receives (W : Matrix γ (Slot n) ℂ) (u v : ℝ) (r : ℕ) (τ c : ℝ) : Prop :=
  ∃ P Q : Op n, Pᴴ = P ∧ P*P = P ∧ r < P.rank ∧ p.mid u v*P = P ∧ chir * P = -P ∧
    Qᴴ = Q ∧ Q*Q = Q ∧ r < Q.rank ∧ p.mid u v*Q = Q ∧ chir * Q = Q ∧
    (∀ x, τ * ‖act P x‖ ≤ c * ‖act W (act P x)‖) ∧
    (∀ x, τ * ‖act Q x‖ ≤ c * ‖act W (act Q x)‖)

theorem Draw.receive (hp : p.support β)
    (hm : 0 < m) (hn : m ≤ 1) (hu : 0 < u) (hv : 0 ≤ v) (hb : v ≤ 1/2)
    (ht : 0 ≤ τ) (hR : ‖R‖ ≤ c) (hS : ‖S‖ ≤ c)
    (hf : p.F = R*W) (hg : p.G = S*W)
    (ha : ‖A‖ + ‖(W-A)*p.K m‖ * (m+2*v) ≤ z)
    (hd : Fintype.card α * (τ*u⁻¹*(c*z)) ≤ ‖μ‖/2)
    (hs : ¬ approximable (p.array m u v) r (‖μ‖/2)) :
    ‖W * p.mid u v‖ ≤ z ∧ p.receives W u v r τ c := by
  have he := (p.mid_cost hp.1 hm W A hu hv hb hn).trans ha
  have h : ∀ J : Matrix α γ ℂ, ‖J‖ ≤ c → ‖J*W*p.mid u v‖ ≤ c*z := by
    intro J hj
    rw [Matrix.mul_assoc]
    exact (l2_opNorm_mul _ _).trans
      (mul_le_mul hj he (norm_nonneg _) ((norm_nonneg _).trans hj))
  obtain ⟨P,Q,a,b,d,e,f,g,i,j,k,l,y,w⟩ := p.resolve hp hm hu ht
    (by rw [hf]; exact h R hR) (by rw [hg]; exact h S hS) hd hs
  rw [hf] at y
  rw [hg] at w
  exact ⟨he,P,Q,a,b,d,e,f,g,i,j,k,l,transfer_lower P R W hR y,transfer_lower Q S W hS w⟩

#print axioms ParityRank.Draw.receives
#print axioms ParityRank.Draw.receive

end ParityRank
end
