import ParityRank.Singular

/-! Both compressed readings must have large singular subspaces. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]
variable {F G : Matrix α ι ℂ} {K E : Matrix ι ι ℂ}
  {r : ℕ} {τ s w e : ℝ}
open scoped ComplexOrder

theorem large_ends (ht : 0 ≤ τ) (ha : ‖F‖ ≤ s) (hb : ‖G‖ ≤ s) (hc : ‖K‖ ≤ w)
    (hp : Fintype.card α * (τ*w*s) ≤ e) (h : ¬ approximable (F*K*Gᴴ) r e) :
    visible F r τ ∧ visible G r τ :=
  ⟨many_readings ht fun m => h (small_row m hb hc hp),
   many_readings ht fun m => h (small_column m ha hc hp)⟩

omit [DecidableEq α] in
theorem support_reading (hs : Eᴴ = E) (hi : E*E = E)
    (h : visible (F*E) r τ) :
    ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P*P = P ∧ r < P.rank ∧ E*P = P ∧
      (∃ W : Matrix α ι ℂ, P = E*Fᴴ*W) ∧
      ∀ x, τ * ‖act P x‖ ≤ ‖act F (act P x)‖ := by
  classical
  obtain ⟨P,h1,h2,h3,⟨W,he⟩,h4⟩ := h
  rw [conjTranspose_mul,hs] at he
  have a : E * P = P := by rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hi]
  refine ⟨P,h1,h2,h3,a,⟨W,he⟩,?_⟩
  intro x
  have b := h4 x
  rwa [compose,← compose E,a] at b

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
theorem compressed (hi : E*E = E) (hs : Eᴴ = E) (hc : E*K = K*E) :
    F*E*K*Gᴴ = (F*E)*(E*K)*(G*E)ᴴ := by
  have a : F*E*E = F*E := by rw [Matrix.mul_assoc,hi]
  have b : F*E*K*E = F*E*K := by rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,a]
  simp only [conjTranspose_mul,hs,← Matrix.mul_assoc,a,b]

variable {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq α] in
theorem transfer_lower (Q : Matrix ι ι ℂ) (A : Matrix α β ℂ) (B : Matrix β ι ℂ)
    (ht : ‖A‖ ≤ s) (h : ∀ x, τ * ‖act Q x‖ ≤ ‖act (A*B) (act Q x)‖) (x : vec ι) :
    τ * ‖act Q x‖ ≤ s * ‖act B (act Q x)‖ := by
  have e := h x
  rw [compose] at e
  exact e.trans ((acting _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))

#print axioms ParityRank.large_ends
#print axioms ParityRank.support_reading
#print axioms ParityRank.compressed
#print axioms ParityRank.transfer_lower

end ParityRank
end
