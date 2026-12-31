import ChargeLimit.Realization

/-! The numerical momentum entries require no differentiation of
a reconstructed scalar limit. Differentiate one test at a time in
the word with a minus sign, and then multiply by -i. -/
noncomputable section
open Paper Complex
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered

def basisVelocity (μ : Fin 4) : Word → Formal
  | [] => 0
  | (l,f)::w => prepend l f (basisVelocity μ w) - ket ((l,partialTest f μ)::w)

def velocitySum (μ : Fin 4) : End :=
  Finsupp.linearCombination ℂ (basisVelocity μ)

lemma velocity_ket (μ : Fin 4) (w : Word) : velocitySum μ (ket w) = basisVelocity μ w := by
  unfold velocitySum ket
  rw [Finsupp.linearCombination_single,one_smul]

namespace Realization
variable {T : QuantumTheory} (W : SectorBase T)

theorem velocity_word (μ : Fin 4) (w : Word) :
    HasDerivAt (orbit T μ (vec (kinBase W) w))
      (evaluation (kinBase W) (basisVelocity μ w)) 0 := by
  let V := kinBase W
  induction w with
  | nil =>
    change HasDerivAt (fun s : ℝ => T.poincare (s • EuclideanSpace.single μ 1) 1 T.vacuum)
      (evaluation V 0) 0
    simp only [W.vacuum_invariant,map_zero]
    exact hasDerivAt_const _ _
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    let d := domainEval V (basisVelocity μ w)
    have hd : HasDerivAt (orbit T μ (vec V w)) (d:T.H) 0 := by
      rw [show (d:T.H) = _ from domainEval_val V (basisVelocity μ w)]
      exact ih
    have he := weak_to_strong V (domain_dense W) (W.poincare_continuous _)
      (field_weak V W.tempered l f μ hd)
    rw [basisVelocity,← domainEval_val,map_sub,prepend_eval,domainEval_ket]
    exact he

theorem velocity_sum (μ : Fin 4) (v : Formal) :
    HasDerivAt (orbit T μ (evaluation (kinBase W) v))
      (evaluation (kinBase W) (velocitySum μ v)) 0 := by
  induction v using atom_induction with
  | hz =>
    unfold orbit
    simp only [map_zero]
    exact hasDerivAt_const _ _
  | ha u v hu hv =>
    unfold orbit
    simp only [map_add]
    exact hu.add hv
  | hs z w =>
    unfold orbit
    simp only [map_smul,velocity_ket,evaluation_ket]
    exact (velocity_word W μ w).const_smul z

lemma momentum_eval (μ : Fin 4) (v : Formal) :
    T.momentum μ (evaluation (kinBase W) v) =
      evaluation (kinBase W) (-I • velocitySum μ v) := by
  change -I • deriv (orbit T μ _) 0 = _
  rw [(velocity_sum W μ v).deriv,map_smul]

theorem momentum_entry (μ : Fin 4) (u v : Formal) :
    ⟪evaluation (kinBase W) u,T.momentum μ (evaluation (kinBase W) v)⟫_ℂ =
      gram (entry (vacuumNumber (kinBase W))) u (-I • velocitySum μ v) := by
  rw [momentum_eval W,pairing]

end Realization
end ChargeLimit.GNS
