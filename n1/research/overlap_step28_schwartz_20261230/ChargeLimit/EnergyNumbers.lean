import ChargeLimit.ConeIff
import ChargeLimit.WordVelocity
import ChargeLimit.PhysicalSpectrum

/-! The numerical energy inequality is equivalent to the full spectral
axiom. The scalar test contains only finite sums and derivatives of tests. -/
noncomputable section
open Paper Complex
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Spectral

def EnergyNumbers (K : MatrixEntry) : Prop :=
  ∀ (s : Fin 2 → ℂ) (v : Formal), 0 ≤
    (∑ μ, spin s μ * gram K v (-I • velocitySum μ v)).re

namespace Realization
variable {T : QuantumTheory} (W : SectorBase T)

lemma domain_onto (D : WordCore W) : Function.Surjective (domainEval (kinBase W)) := by
  intro u
  induction D u using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨ket w,domainEval_ket _ _⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | smul z y _ hy =>
    obtain ⟨v,rfl⟩ := hy
    exact ⟨z • v,map_smul _ _ _⟩

lemma spectrum_iff : SpectrumCondition T ↔
    ∀ s, (translationCore W).Nonnegative (spin s) := by
  rw [← (translationCore W).cone_iff]
  exact ⟨fun hs f h => hs f (fun p a b => h p ⟨a,b⟩),
    fun hs f h => hs f (fun p hp => h p hp.1 hp.2)⟩

lemma numerical (s : Fin 2 → ℂ) (v : Formal) :
    ⟪(domainEval (kinBase W) v:T.H),
      (translationCore W).combine (spin s) (domainEval (kinBase W) v)⟫_ℂ =
    ∑ μ, spin s μ * gram (entry (vacuumNumber (kinBase W))) v (-I • velocitySum μ v) := by
  rw [Spectral.Rep.Core.combine_apply,inner_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [inner_smul_right]
  have he := momentum_entry W μ v v
  rw [← domainEval_val] at he
  exact congrArg _ he

theorem energy (hs : SpectrumCondition T) : EnergyNumbers (entry (vacuumNumber (kinBase W))) := by
  intro s v
  rw [← numerical W]
  exact (spectrum_iff W).mp hs s _

theorem spectrum (D : WordCore W) (h : EnergyNumbers (entry (vacuumNumber (kinBase W)))) :
    SpectrumCondition T := by
  apply (spectrum_iff W).mpr
  intro s u
  obtain ⟨v,rfl⟩ := domain_onto W D u
  rw [numerical]
  exact h s v

end Realization
end ChargeLimit.GNS
