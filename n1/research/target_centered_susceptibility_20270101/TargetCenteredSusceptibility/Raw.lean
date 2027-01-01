import TargetCenteredSusceptibility.Moments

/-! Integrating the two moments with the original Wilson weight. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeReparam
open Paper Matrix MeasureTheory Polynomial
open DoubledMassTarget DoubledMassNativeJets DoubledMassNativePhase
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- The first two integrated raw moments under the index condition on the support. -/
theorem native_raw_jets (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hz : vacuumZ N β c ≠ 0)
    (h0 : Integrable (nativeDensity β c (1 : Grassmann N)) (gaugeMeasure (N*2)))
    (h2 : Integrable (nativeDensity β c ((1/2:ℂ) • (bareAddMark N)^2)) (gaugeMeasure (N*2)))
    (hs : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
        Regular (fermionLinks U) ∧ ∃ k : ℤ,
        latticeIndex (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U)=4*k) :
    rawAddFirst N β c=6*(Fintype.card (Lattice N):ℂ) ∧
    rawAddSecond N β c=((6*Fintype.card (Lattice N)).choose 2:ℂ)+actualCenterSecond N β c := by
  let d := pfDegree N
  let F (U : GaugeField (N*2)) : ℂ := (wilsonWeight β c U:ℂ) *
    berezin (gaussian (onSpin chargeConj*actualD U) *
      ((1/2:ℂ) • (quad (onSpin chargeConj*(1-actualD U)))^2))
  have e₁ : ∀ U : GaugeField (N*2), nativeDensity β c (bareAddMark N) U =
      (d:ℂ)*nativeDensity β c (1 : Grassmann N) U := by
    intro U
    by_cases hw : wilsonWeight β c U=0
    · simp [nativeDensity,hw]
    · obtain ⟨h,k,hidx⟩ := hs U hw
      have e := (point_raw_moments (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U) h k hidx).1
      unfold nativeDensity
      rw [mul_one]
      change _ * berezin (gaussian (onSpin chargeConj*overlap _ (fermionLinks U))*bareAddMark N) = _
      rw [e]
      dsimp [d,actualD]
      ring
  have e₂ : ∀ U : GaugeField (N*2), F U =
      nativeDensity β c ((1/2:ℂ) • (bareAddMark N)^2) U -
      (d.choose 2:ℂ)*nativeDensity β c (1 : Grassmann N) U := by
    intro U
    by_cases hw : wilsonWeight β c U=0
    · simp [F,nativeDensity,hw]
    · obtain ⟨h,k,hidx⟩ := hs U hw
      have e := (point_raw_moments (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U) h k hidx).2
      unfold F nativeDensity actualD
      rw [mul_one,e]
      ring
  have hZ : (∫ U, nativeDensity β c (1 : Grassmann N) U ∂gaugeMeasure (N*2)) =
      vacuumZ N β c := rfl
  have hfirst : rawAddFirst N β c = (d:ℂ) := by
    unfold rawAddFirst latticeIntegral
    change (∫ U, nativeDensity β c (bareAddMark N) U ∂gaugeMeasure (N*2)) /
      vacuumZ N β c = _
    simp_rw [e₁]
    rw [integral_const_mul,hZ,mul_div_cancel_right₀ _ hz]
  have hsecond : actualCenterSecond N β c=rawAddSecond N β c-(d.choose 2:ℂ) := by
    unfold actualCenterSecond
    change (∫ U, F U ∂gaugeMeasure (N*2))/vacuumZ N β c = _
    simp_rw [e₂]
    rw [integral_sub h2 (h0.const_mul _),integral_const_mul,hZ]
    unfold rawAddSecond latticeIntegral
    change ((∫ U, nativeDensity β c ((1/2:ℂ) • (bareAddMark N)^2) U ∂gaugeMeasure (N*2)) -
      (d.choose 2:ℂ)*vacuumZ N β c)/vacuumZ N β c =
      (∫ U, nativeDensity β c ((1/2:ℂ) • (bareAddMark N)^2) U ∂gaugeMeasure (N*2)) /
      vacuumZ N β c - (d.choose 2:ℂ)
    field_simp [hz]
  rw [hfirst]
  have hd : d=6*Fintype.card (Lattice N) := pfDegree_eq N
  rw [hd] at hsecond ⊢
  push_cast
  exact ⟨rfl,by linear_combination -hsecond⟩

end
end DoubledMassNativeReparam
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.native_raw_jets
