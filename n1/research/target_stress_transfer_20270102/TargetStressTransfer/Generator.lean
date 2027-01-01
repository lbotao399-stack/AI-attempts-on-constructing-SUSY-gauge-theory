import TargetStressDecay.Final

/-! Bounded restrictions of the actual four translation generators. The test extending the symbol outside the band has no role in its value there. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
def cutoff (E : ℝ) : GoT.Test := (exists_low_cutoff (lt_add_one E)).choose

def momentum (E : ℝ) (μ : Fin 4) : Op := smear U (mom μ (cutoff E))

theorem reproduce (sp : U.SpectrumIn forwardCone) {E : ℝ} {x : H} (hx : x ∈ U.low E) :
    smear U (cutoff E) x = x :=
  smear_low_eq_self U isClosed_forwardCone subset_rfl sp hx _
    (exists_low_cutoff (lt_add_one E)).choose_spec.2.2.1

theorem smooth_low (sp : U.SpectrumIn forwardCone) {E : ℝ} {x : H} (hx : x ∈ U.low E) :
    x ∈ U.smooth := by
  have r := smear_mem_smooth U (cutoff E) x
  rwa [reproduce U sp hx] at r

theorem on_low (sp : U.SpectrumIn forwardCone) (μ : Fin 4)
    {E : ℝ} (x : U.smooth) (hx : (x : H) ∈ U.low E) :
    (U.P μ x : H) = momentum U E μ x :=
  P_smear U μ _ x x (reproduce U sp hx).symm

theorem momentum_star (E : ℝ) (μ : Fin 4) :
    star (momentum U E μ) = momentum U E μ := by
  have eq : ∀ p, ∃ s : ℝ, symbol (mom μ (cutoff E)) p = s := by
    intro p
    obtain ⟨r,_,_,h⟩ := (exists_low_cutoff (lt_add_one E)).choose_spec.2.2.2 p
    exact ⟨p μ * r, by rw [symbol_mom,show symbol (cutoff E) p = r from h,Complex.ofReal_mul]⟩
  ext v
  apply ext_inner_right ℂ
  intro w
  change ⟪ContinuousLinearMap.adjoint (momentum U E μ) v,w⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (Energy.smear_symm U _ eq _ _).symm

theorem band_star (E : ℝ) : star (band U E) = band U E := by
  ext v
  apply ext_inner_right ℂ
  intro w
  change ⟪ContinuousLinearMap.adjoint (band U E) v,w⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  letI := TargetStressDecay.complete U E
  exact ((U.low E).starProjection_isSymmetric v w).symm

theorem band_momentum (E F : ℝ) (μ : Fin 4) :
    band U F * momentum U E μ = momentum U E μ * band U F :=
  smear_commutes U _ F

end
end TargetStressTransfer

#print axioms TargetStressTransfer.cutoff
#print axioms TargetStressTransfer.momentum
#print axioms TargetStressTransfer.reproduce
#print axioms TargetStressTransfer.smooth_low
#print axioms TargetStressTransfer.on_low
#print axioms TargetStressTransfer.momentum_star
#print axioms TargetStressTransfer.band_star
#print axioms TargetStressTransfer.band_momentum
