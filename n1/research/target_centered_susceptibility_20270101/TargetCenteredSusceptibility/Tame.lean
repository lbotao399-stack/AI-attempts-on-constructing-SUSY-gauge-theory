import TargetCenteredSusceptibility.Guard

/-! Integrability for every mass coefficient. The auxiliary mask is removed before integration. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

theorem direction (center : Bool) :
    ContinuousOn (fun U : GaugeField (N*2) => nativeB U center)
      {U | Regular (fermionLinks U)} := by
  cases center
  · exact continuousOn_const
  · exact continuousOn_const.mul
      (continuousOn_const.sub ((overlap_continuous (opposite N)).comp
        links_continuous.continuousOn fun _ h => h))

theorem powers (center : Bool) (j : ℕ) :
    Tame (fun U : GaugeField (N*2) =>
      (quad (masked (fun V => nativeB V center) U))^j) := by
  induction j with
  | zero => simpa only [pow_zero] using
      (tame_const (X := GaugeField (N*2)) (1 : Grassmann N))
  | succ j ih =>
    simp only [pow_succ]
    exact ih.mul (tame_form (direction center))

theorem integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (center : Bool) (j : ℕ) :
    Integrable (jetDensity (N:=N) β c center j) (gaugeMeasure (N*2)) := by
  have s := (Paper.step03 (N:=N)).2.2.2 β c hc _ (powers (N:=N) center j)
  refine (s.div_const (j.factorial:ℂ)).congr (ae_of_all _ ?_)
  intro U
  by_cases h : wilsonWeight β c U = 0
  · simp [jetDensity,h]
  · have a : Regular (fermionLinks U) := (wilsonFamily N β hc).regular U h
    dsimp only
    rw [masked_eq _ a]
    rfl

theorem center_all (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℂ) :
    (nativePoly N β c true).eval t = actualCenterPartition N β c t :=
  center_eval N β c t (fun j _ => integrable N β hc true j)

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.direction
#print axioms TargetCenteredSusceptibility.powers
#print axioms TargetCenteredSusceptibility.integrable
#print axioms TargetCenteredSusceptibility.center_all
