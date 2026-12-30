import ParityRank.Reading
import ParityRank.Middle

/-! Large readings on separate subspaces of the actual positive and negative chiral bands. -/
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

def Draw.sees (u v : ℝ) (r : ℕ) (τ : ℝ) : Prop :=
  ∃ P Q : Op n, Pᴴ = P ∧ P*P = P ∧ r < P.rank ∧ p.mid u v*P = P ∧ chir * P = -P ∧
    Qᴴ = Q ∧ Q*Q = Q ∧ r < Q.rank ∧ p.mid u v*Q = Q ∧ chir * Q = Q ∧
    (∀ x, τ * ‖act P x‖ ≤ ‖act p.F (act P x)‖) ∧
    (∀ x, τ * ‖act Q x‖ ≤ ‖act p.G (act Q x)‖)

theorem Draw.resolve (hp : p.support β) (hm : 0 < m) (hu : 0 < u)
    (ht : 0 ≤ τ) (ha : ‖p.F * p.mid u v‖ ≤ s) (hb : ‖p.G * p.mid u v‖ ≤ s)
    (hd : Fintype.card α * (τ*u⁻¹*s) ≤ ‖μ‖/2)
    (hs : ¬ approximable (p.array m u v) r (‖μ‖/2)) :
    p.sees u v r τ := by
  have hi := p.mid_proj u v
  have he := p.mid_self u v
  have hc : p.mid u v * p.K m = p.K m * p.mid u v := mask_center hp.1 hm _
  rw [Draw.array,compressed hi he hc] at hs
  obtain ⟨a,b⟩ := large_ends ht ha hb (p.mid_upper hp.1 hm hu v).upper hd hs
  obtain ⟨P,f,g,i,k,⟨W,w⟩,l⟩ := support_reading he hi a
  obtain ⟨Q,f',g',i',k',⟨X,y⟩,l'⟩ := support_reading he hi b
  have hf : chir * p.Fᴴ = -p.Fᴴ := by
    have m := congrArg Matrix.conjTranspose hp.2.1
    rwa [conjTranspose_mul,show (chir (n:=n))ᴴ = chir from actual_chir_star,
      conjTranspose_neg] at m
  have hch : p.mid u v * chir = chir * p.mid u v := mask_chir hp.1 _
  refine ⟨P,Q,f,g,i,k,?_,f',g',i',k',?_,l,l'⟩
  · rw [w,← Matrix.mul_assoc,← Matrix.mul_assoc,← hch,Matrix.mul_assoc _ chir,
      hf,Matrix.mul_neg,Matrix.neg_mul]
  · rw [y,← Matrix.mul_assoc,← Matrix.mul_assoc,← hch,Matrix.mul_assoc _ chir,hp.2.2]

#print axioms ParityRank.Draw.sees
#print axioms ParityRank.Draw.resolve

end ParityRank
end
