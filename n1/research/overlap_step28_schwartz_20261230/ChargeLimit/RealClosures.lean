import ChargeLimit.RealForms
import ChargeLimit.ClosedPair

/-! Passage from core adjoints to closed operators using a single
energy inequality for the whole multiplet. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {Q S : WeylPair D} {F : Flow D}

lemma Flow.Commutes.dual {A B : D →ₗ[ℂ] H} (h : F.Commutes A) (hd : Dense (D : Set H))
    (ha : ∀ u v : D, ⟪B u,(v:H)⟫_ℂ = ⟪(u:H),A v⟫_ℂ) : F.Commutes B := by
  intro t u
  apply hd.eq_of_inner_right ℂ
  intro v hv
  change ⟪((⟨v,hv⟩:D):H),B (F.act t u)⟫_ℂ = ⟪((⟨v,hv⟩:D):H),F.U t (B u)⟫_ℂ
  rw [← reverse_inner ha,Flow.act_val,Flow.move_back,Flow.move_back F t v,← h]
  exact reverse_inner ha _ _

structure Controlled (F : Flow D) (Q S : WeylPair D) : Prop where
  dense : Dense (D : Set H)
  adj : ∀ α, ∀ b u : D, ⟪S α b,(u:H)⟫_ℂ = ⟪(b:H),Q α u⟫_ℂ
  commutes : ∀ α, F.Commutes (Q α)
  energy : ∀ u, familyEnergy Q S u ≤ 4 * ‖(u:H)‖ * ‖F.velocity u‖

namespace Controlled
variable (h : Controlled F Q S)
include h

lemma star_commutes (α : Fin 2) : F.Commutes (S α) :=
  (h.commutes α).dual h.dense (h.adj α)

lemma control (α : Fin 2) : F.EnergyControl (Q α) 4 ∧ F.EnergyControl (S α) 4 := by
  have he (u : D) := (individual Q S u α).trans (h.energy u)
  exact ⟨⟨by norm_num,fun u => (le_add_of_nonneg_left (sq_nonneg _)).trans (he u)⟩,
    ⟨by norm_num,fun u => (le_add_of_nonneg_right (sq_nonneg _)).trans (he u)⟩⟩

lemma control_real (a : Fin 2 → ℂ) :
    F.EnergyControl (realForm Q S a) (16 * (‖a 0‖^2 + ‖a 1‖^2)) := by
  refine ⟨by positivity,fun u => ?_⟩
  refine (real_square Q S a u).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.energy u) (show 0 ≤
    4 * (‖a 0‖^2 + ‖a 1‖^2) by positivity)).trans ?_
  exact le_of_eq (by ring)

variable [CompleteSpace H]

theorem mutually_adjoint (α : Fin 2) :
    (operator (Q α)).closure = (operator (S α)).adjoint ∧
    (operator (S α)).closure = (operator (Q α)).adjoint :=
  ⟨Flow.maximal h.dense (h.adj α) (h.commutes α) (h.star_commutes α) (h.control α).1,
    Flow.maximal h.dense (reverse_inner (h.adj α)) (h.star_commutes α) (h.commutes α)
      (h.control α).2⟩

theorem closed_adjoint (α : Fin 2) :
    (operator (Q α)).closure.adjoint = (operator (S α)).closure ∧
    (operator (S α)).closure.adjoint = (operator (Q α)).closure := by
  obtain ⟨_,_,hQ,hS,_⟩ := closable h.dense (h.adj α)
  exact ⟨(adjoint_closure _ h.dense hQ).trans (h.mutually_adjoint α).2.symm,
    (adjoint_closure _ h.dense hS).trans (h.mutually_adjoint α).1.symm⟩

theorem real_selfadjoint (a : Fin 2 → ℂ) :
    IsSelfAdjoint (operator (realForm Q S a)).closure :=
  Flow.selfadjoint h.dense (real_symmetric h.adj a)
    (real_commutes h.commutes h.star_commutes a) (h.control_real a)

end Controlled
end ChargeLimit
