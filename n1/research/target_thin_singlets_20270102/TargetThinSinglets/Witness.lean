import TargetThinSinglets.Radii

/-! A single realization suffices for the full probe. This direction needs no bounds on separated words or on the fitting inverse. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
theorem realize {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hp : 0 < p m) (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hr : ∀ᶠ n in atTop, recovery (A.Z m n) (r n)) :
    (∀ q, centerAt c K β' m q) ↔
      ∃ Y : RawArray p K A.Z, ∃ ι, IsBare Y A.mix ι ∧
        ∀ j, upper (fun n => (K m n : ℝ)) (sample Y c β' hp r j) := by
  have a : ∀ᶠ n in atTop, Blocks (A.Z m n) := Eventually.of_forall (A.blocks m)
  constructor
  · intro b
    obtain ⟨Y,ι,hY⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
    exact ⟨Y,ι,hY,(sample_iff Y hc hp hk a hr).mp b⟩
  · rintro ⟨Y,_,_,t⟩
    exact (sample_iff Y hc hp hk a hr).mpr t

theorem any_presentation {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hp : 0 < p m) (Y Y' : RawArray p K A.Z) {r' : ℕ → Bool → ℂ}
    (hr : ∀ᶠ n in atTop, recovery (A.Z m n) (r n))
    (hr' : ∀ᶠ n in atTop, recovery (A.Z m n) (r' n)) :
    ∀ᶠ n in atTop, ∀ j, sample Y c β' hp r j n = sample Y' c β' hp r' j n := by
  filter_upwards [hr,hr'] with n hn hn' j
  rw [sample_eq hc hp (A.blocks m n) hn j,sample_eq hc hp (A.blocks m n) hn' j]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.realize
#print axioms TargetThinSinglets.any_presentation
